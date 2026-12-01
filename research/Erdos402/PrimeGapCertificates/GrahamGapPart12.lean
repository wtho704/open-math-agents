import GrahamGapCore

namespace GrahamPrimeGaps.Part12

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
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_461 : Nat.Prime 461 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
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

private theorem prime_569 : Nat.Prime 569 := by
  refine primeOfLucasCertificate 569 3 [(2, 3), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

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

private theorem prime_653 : Nat.Prime 653 := by
  refine primeOfLucasCertificate 653 2 [(2, 2), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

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

private theorem prime_701 : Nat.Prime 701 := by
  refine primeOfLucasCertificate 701 2 [(2, 2), (5, 2), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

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

private theorem prime_839 : Nat.Prime 839 := by
  refine primeOfLucasCertificate 839 11 [(2, 1), (419, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_419, by reduce_mod_char; decide⟩

private theorem prime_857 : Nat.Prime 857 := by
  refine primeOfLucasCertificate 857 3 [(2, 3), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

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

private theorem prime_1021 : Nat.Prime 1021 := by
  refine primeOfLucasCertificate 1021 10 [(2, 2), (3, 1), (5, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1033 : Nat.Prime 1033 := by
  refine primeOfLucasCertificate 1033 5 [(2, 3), (3, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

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

private theorem prime_1069 : Nat.Prime 1069 := by
  refine primeOfLucasCertificate 1069 6 [(2, 2), (3, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_1087 : Nat.Prime 1087 := by
  refine primeOfLucasCertificate 1087 3 [(2, 1), (3, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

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

private theorem prime_1213 : Nat.Prime 1213 := by
  refine primeOfLucasCertificate 1213 2 [(2, 2), (3, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_1217 : Nat.Prime 1217 := by
  refine primeOfLucasCertificate 1217 3 [(2, 6), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_1223 : Nat.Prime 1223 := by
  refine primeOfLucasCertificate 1223 5 [(2, 1), (13, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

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

private theorem prime_1303 : Nat.Prime 1303 := by
  refine primeOfLucasCertificate 1303 6 [(2, 1), (3, 1), (7, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1373 : Nat.Prime 1373 := by
  refine primeOfLucasCertificate 1373 2 [(2, 2), (7, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_1427 : Nat.Prime 1427 := by
  refine primeOfLucasCertificate 1427 2 [(2, 1), (23, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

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

private theorem prime_1451 : Nat.Prime 1451 := by
  refine primeOfLucasCertificate 1451 2 [(2, 1), (5, 2), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_1453 : Nat.Prime 1453 := by
  refine primeOfLucasCertificate 1453 2 [(2, 2), (3, 1), (11, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_1489 : Nat.Prime 1489 := by
  refine primeOfLucasCertificate 1489 14 [(2, 4), (3, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1523 : Nat.Prime 1523 := by
  refine primeOfLucasCertificate 1523 2 [(2, 1), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_1531 : Nat.Prime 1531 := by
  refine primeOfLucasCertificate 1531 2 [(2, 1), (3, 2), (5, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1697 : Nat.Prime 1697 := by
  refine primeOfLucasCertificate 1697 3 [(2, 5), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_1733 : Nat.Prime 1733 := by
  refine primeOfLucasCertificate 1733 2 [(2, 2), (433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_433, by reduce_mod_char; decide⟩

private theorem prime_1789 : Nat.Prime 1789 := by
  refine primeOfLucasCertificate 1789 6 [(2, 2), (3, 1), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_1801 : Nat.Prime 1801 := by
  refine primeOfLucasCertificate 1801 11 [(2, 3), (3, 2), (5, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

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

private theorem prime_1973 : Nat.Prime 1973 := by
  refine primeOfLucasCertificate 1973 2 [(2, 2), (17, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_1997 : Nat.Prime 1997 := by
  refine primeOfLucasCertificate 1997 2 [(2, 2), (499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_499, by reduce_mod_char; decide⟩

private theorem prime_2011 : Nat.Prime 2011 := by
  refine primeOfLucasCertificate 2011 3 [(2, 1), (3, 1), (5, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_2069 : Nat.Prime 2069 := by
  refine primeOfLucasCertificate 2069 2 [(2, 2), (11, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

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

private theorem prime_2141 : Nat.Prime 2141 := by
  refine primeOfLucasCertificate 2141 2 [(2, 2), (5, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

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

private theorem prime_2333 : Nat.Prime 2333 := by
  refine primeOfLucasCertificate 2333 2 [(2, 2), (11, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_2383 : Nat.Prime 2383 := by
  refine primeOfLucasCertificate 2383 5 [(2, 1), (3, 1), (397, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_397, by reduce_mod_char; decide⟩

private theorem prime_2447 : Nat.Prime 2447 := by
  refine primeOfLucasCertificate 2447 5 [(2, 1), (1223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1223, by reduce_mod_char; decide⟩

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

private theorem prime_2543 : Nat.Prime 2543 := by
  refine primeOfLucasCertificate 2543 5 [(2, 1), (31, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_2633 : Nat.Prime 2633 := by
  refine primeOfLucasCertificate 2633 3 [(2, 3), (7, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2677 : Nat.Prime 2677 := by
  refine primeOfLucasCertificate 2677 2 [(2, 2), (3, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_2797 : Nat.Prime 2797 := by
  refine primeOfLucasCertificate 2797 2 [(2, 2), (3, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_2801 : Nat.Prime 2801 := by
  refine primeOfLucasCertificate 2801 3 [(2, 4), (5, 2), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_2803 : Nat.Prime 2803 := by
  refine primeOfLucasCertificate 2803 2 [(2, 1), (3, 1), (467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_467, by reduce_mod_char; decide⟩

private theorem prime_2837 : Nat.Prime 2837 := by
  refine primeOfLucasCertificate 2837 2 [(2, 2), (709, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_709, by reduce_mod_char; decide⟩

private theorem prime_2857 : Nat.Prime 2857 := by
  refine primeOfLucasCertificate 2857 11 [(2, 3), (3, 1), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_2917 : Nat.Prime 2917 := by
  refine primeOfLucasCertificate 2917 5 [(2, 2), (3, 6)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_3001 : Nat.Prime 3001 := by
  refine primeOfLucasCertificate 3001 14 [(2, 3), (3, 1), (5, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_3019 : Nat.Prime 3019 := by
  refine primeOfLucasCertificate 3019 2 [(2, 1), (3, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_3041 : Nat.Prime 3041 := by
  refine primeOfLucasCertificate 3041 3 [(2, 5), (5, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_3109 : Nat.Prime 3109 := by
  refine primeOfLucasCertificate 3109 6 [(2, 2), (3, 1), (7, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_3329 : Nat.Prime 3329 := by
  refine primeOfLucasCertificate 3329 3 [(2, 8), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_3389 : Nat.Prime 3389 := by
  refine primeOfLucasCertificate 3389 3 [(2, 2), (7, 1), (11, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_3463 : Nat.Prime 3463 := by
  refine primeOfLucasCertificate 3463 3 [(2, 1), (3, 1), (577, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_577, by reduce_mod_char; decide⟩

private theorem prime_3467 : Nat.Prime 3467 := by
  refine primeOfLucasCertificate 3467 2 [(2, 1), (1733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1733, by reduce_mod_char; decide⟩

private theorem prime_3491 : Nat.Prime 3491 := by
  refine primeOfLucasCertificate 3491 2 [(2, 1), (5, 1), (349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩

private theorem prime_3517 : Nat.Prime 3517 := by
  refine primeOfLucasCertificate 3517 2 [(2, 2), (3, 1), (293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩

private theorem prime_3547 : Nat.Prime 3547 := by
  refine primeOfLucasCertificate 3547 2 [(2, 1), (3, 2), (197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩

private theorem prime_3607 : Nat.Prime 3607 := by
  refine primeOfLucasCertificate 3607 5 [(2, 1), (3, 1), (601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_601, by reduce_mod_char; decide⟩

private theorem prime_3613 : Nat.Prime 3613 := by
  refine primeOfLucasCertificate 3613 2 [(2, 2), (3, 1), (7, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_3677 : Nat.Prime 3677 := by
  refine primeOfLucasCertificate 3677 2 [(2, 2), (919, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_919, by reduce_mod_char; decide⟩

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

private theorem prime_3803 : Nat.Prime 3803 := by
  refine primeOfLucasCertificate 3803 2 [(2, 1), (1901, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1901, by reduce_mod_char; decide⟩

private theorem prime_3821 : Nat.Prime 3821 := by
  refine primeOfLucasCertificate 3821 3 [(2, 2), (5, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_3919 : Nat.Prime 3919 := by
  refine primeOfLucasCertificate 3919 3 [(2, 1), (3, 1), (653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_653, by reduce_mod_char; decide⟩

private theorem prime_3989 : Nat.Prime 3989 := by
  refine primeOfLucasCertificate 3989 2 [(2, 2), (997, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_997, by reduce_mod_char; decide⟩

private theorem prime_4073 : Nat.Prime 4073 := by
  refine primeOfLucasCertificate 4073 3 [(2, 3), (509, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_509, by reduce_mod_char; decide⟩

private theorem prime_4133 : Nat.Prime 4133 := by
  refine primeOfLucasCertificate 4133 2 [(2, 2), (1033, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1033, by reduce_mod_char; decide⟩

private theorem prime_4271 : Nat.Prime 4271 := by
  refine primeOfLucasCertificate 4271 7 [(2, 1), (5, 1), (7, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_4349 : Nat.Prime 4349 := by
  refine primeOfLucasCertificate 4349 2 [(2, 2), (1087, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1087, by reduce_mod_char; decide⟩

private theorem prime_4363 : Nat.Prime 4363 := by
  refine primeOfLucasCertificate 4363 2 [(2, 1), (3, 1), (727, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_727, by reduce_mod_char; decide⟩

private theorem prime_4567 : Nat.Prime 4567 := by
  refine primeOfLucasCertificate 4567 3 [(2, 1), (3, 1), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_4583 : Nat.Prime 4583 := by
  refine primeOfLucasCertificate 4583 5 [(2, 1), (29, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_4643 : Nat.Prime 4643 := by
  refine primeOfLucasCertificate 4643 5 [(2, 1), (11, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_4721 : Nat.Prime 4721 := by
  refine primeOfLucasCertificate 4721 6 [(2, 4), (5, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_4789 : Nat.Prime 4789 := by
  refine primeOfLucasCertificate 4789 2 [(2, 2), (3, 2), (7, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_4877 : Nat.Prime 4877 := by
  refine primeOfLucasCertificate 4877 2 [(2, 2), (23, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_4889 : Nat.Prime 4889 := by
  refine primeOfLucasCertificate 4889 3 [(2, 3), (13, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_5153 : Nat.Prime 5153 := by
  refine primeOfLucasCertificate 5153 5 [(2, 5), (7, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_5297 : Nat.Prime 5297 := by
  refine primeOfLucasCertificate 5297 3 [(2, 4), (331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_331, by reduce_mod_char; decide⟩

private theorem prime_5347 : Nat.Prime 5347 := by
  refine primeOfLucasCertificate 5347 3 [(2, 1), (3, 5), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_5351 : Nat.Prime 5351 := by
  refine primeOfLucasCertificate 5351 11 [(2, 1), (5, 2), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_6449 : Nat.Prime 6449 := by
  refine primeOfLucasCertificate 6449 3 [(2, 4), (13, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_6761 : Nat.Prime 6761 := by
  refine primeOfLucasCertificate 6761 3 [(2, 3), (5, 1), (13, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_6779 : Nat.Prime 6779 := by
  refine primeOfLucasCertificate 6779 2 [(2, 1), (3389, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3389, by reduce_mod_char; decide⟩

private theorem prime_6949 : Nat.Prime 6949 := by
  refine primeOfLucasCertificate 6949 2 [(2, 2), (3, 2), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_7043 : Nat.Prime 7043 := by
  refine primeOfLucasCertificate 7043 2 [(2, 1), (7, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_7057 : Nat.Prime 7057 := by
  refine primeOfLucasCertificate 7057 5 [(2, 4), (3, 2), (7, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_7219 : Nat.Prime 7219 := by
  refine primeOfLucasCertificate 7219 2 [(2, 1), (3, 2), (401, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_401, by reduce_mod_char; decide⟩

private theorem prime_7481 : Nat.Prime 7481 := by
  refine primeOfLucasCertificate 7481 6 [(2, 3), (5, 1), (11, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_7549 : Nat.Prime 7549 := by
  refine primeOfLucasCertificate 7549 2 [(2, 2), (3, 1), (17, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_7649 : Nat.Prime 7649 := by
  refine primeOfLucasCertificate 7649 3 [(2, 5), (239, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_239, by reduce_mod_char; decide⟩

private theorem prime_7789 : Nat.Prime 7789 := by
  refine primeOfLucasCertificate 7789 2 [(2, 2), (3, 1), (11, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_8111 : Nat.Prime 8111 := by
  refine primeOfLucasCertificate 8111 11 [(2, 1), (5, 1), (811, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_811, by reduce_mod_char; decide⟩

private theorem prime_8387 : Nat.Prime 8387 := by
  refine primeOfLucasCertificate 8387 2 [(2, 1), (7, 1), (599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_599, by reduce_mod_char; decide⟩

private theorem prime_8443 : Nat.Prime 8443 := by
  refine primeOfLucasCertificate 8443 2 [(2, 1), (3, 2), (7, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_8543 : Nat.Prime 8543 := by
  refine primeOfLucasCertificate 8543 5 [(2, 1), (4271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_4271, by reduce_mod_char; decide⟩

private theorem prime_8647 : Nat.Prime 8647 := by
  refine primeOfLucasCertificate 8647 3 [(2, 1), (3, 1), (11, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_8693 : Nat.Prime 8693 := by
  refine primeOfLucasCertificate 8693 2 [(2, 2), (41, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_8731 : Nat.Prime 8731 := by
  refine primeOfLucasCertificate 8731 2 [(2, 1), (3, 2), (5, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_9187 : Nat.Prime 9187 := by
  refine primeOfLucasCertificate 9187 3 [(2, 1), (3, 1), (1531, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1531, by reduce_mod_char; decide⟩

private theorem prime_9277 : Nat.Prime 9277 := by
  refine primeOfLucasCertificate 9277 5 [(2, 2), (3, 1), (773, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_773, by reduce_mod_char; decide⟩

private theorem prime_9421 : Nat.Prime 9421 := by
  refine primeOfLucasCertificate 9421 2 [(2, 2), (3, 1), (5, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_9437 : Nat.Prime 9437 := by
  refine primeOfLucasCertificate 9437 2 [(2, 2), (7, 1), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_9533 : Nat.Prime 9533 := by
  refine primeOfLucasCertificate 9533 2 [(2, 2), (2383, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2383, by reduce_mod_char; decide⟩

private theorem prime_10061 : Nat.Prime 10061 := by
  refine primeOfLucasCertificate 10061 3 [(2, 2), (5, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_10259 : Nat.Prime 10259 := by
  refine primeOfLucasCertificate 10259 2 [(2, 1), (23, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_11159 : Nat.Prime 11159 := by
  refine primeOfLucasCertificate 11159 7 [(2, 1), (7, 1), (797, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_797, by reduce_mod_char; decide⟩

private theorem prime_11213 : Nat.Prime 11213 := by
  refine primeOfLucasCertificate 11213 2 [(2, 2), (2803, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2803, by reduce_mod_char; decide⟩

private theorem prime_11369 : Nat.Prime 11369 := by
  refine primeOfLucasCertificate 11369 3 [(2, 3), (7, 2), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_11471 : Nat.Prime 11471 := by
  refine primeOfLucasCertificate 11471 11 [(2, 1), (5, 1), (31, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_11783 : Nat.Prime 11783 := by
  refine primeOfLucasCertificate 11783 5 [(2, 1), (43, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_12043 : Nat.Prime 12043 := by
  refine primeOfLucasCertificate 12043 2 [(2, 1), (3, 3), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_13619 : Nat.Prime 13619 := by
  refine primeOfLucasCertificate 13619 2 [(2, 1), (11, 1), (619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_619, by reduce_mod_char; decide⟩

private theorem prime_13687 : Nat.Prime 13687 := by
  refine primeOfLucasCertificate 13687 3 [(2, 1), (3, 1), (2281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2281, by reduce_mod_char; decide⟩

private theorem prime_13901 : Nat.Prime 13901 := by
  refine primeOfLucasCertificate 13901 2 [(2, 2), (5, 2), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_13907 : Nat.Prime 13907 := by
  refine primeOfLucasCertificate 13907 2 [(2, 1), (17, 1), (409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_409, by reduce_mod_char; decide⟩

private theorem prime_14327 : Nat.Prime 14327 := by
  refine primeOfLucasCertificate 14327 5 [(2, 1), (13, 1), (19, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_14461 : Nat.Prime 14461 := by
  refine primeOfLucasCertificate 14461 2 [(2, 2), (3, 1), (5, 1), (241, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩

private theorem prime_14683 : Nat.Prime 14683 := by
  refine primeOfLucasCertificate 14683 3 [(2, 1), (3, 1), (2447, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2447, by reduce_mod_char; decide⟩

private theorem prime_14759 : Nat.Prime 14759 := by
  refine primeOfLucasCertificate 14759 17 [(2, 1), (47, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_15299 : Nat.Prime 15299 := by
  refine primeOfLucasCertificate 15299 2 [(2, 1), (7649, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7649, by reduce_mod_char; decide⟩

private theorem prime_16063 : Nat.Prime 16063 := by
  refine primeOfLucasCertificate 16063 5 [(2, 1), (3, 1), (2677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2677, by reduce_mod_char; decide⟩

private theorem prime_16553 : Nat.Prime 16553 := by
  refine primeOfLucasCertificate 16553 3 [(2, 3), (2069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2069, by reduce_mod_char; decide⟩

private theorem prime_17387 : Nat.Prime 17387 := by
  refine primeOfLucasCertificate 17387 2 [(2, 1), (8693, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_8693, by reduce_mod_char; decide⟩

private theorem prime_17851 : Nat.Prime 17851 := by
  refine primeOfLucasCertificate 17851 2 [(2, 1), (3, 1), (5, 2), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_20369 : Nat.Prime 20369 := by
  refine primeOfLucasCertificate 20369 3 [(2, 4), (19, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_20483 : Nat.Prime 20483 := by
  refine primeOfLucasCertificate 20483 5 [(2, 1), (7, 2), (11, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_22189 : Nat.Prime 22189 := by
  refine primeOfLucasCertificate 22189 2 [(2, 2), (3, 1), (43, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_22739 : Nat.Prime 22739 := by
  refine primeOfLucasCertificate 22739 2 [(2, 1), (11369, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11369, by reduce_mod_char; decide⟩

private theorem prime_24709 : Nat.Prime 24709 := by
  refine primeOfLucasCertificate 24709 2 [(2, 2), (3, 1), (29, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_25903 : Nat.Prime 25903 := by
  refine primeOfLucasCertificate 25903 5 [(2, 1), (3, 2), (1439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1439, by reduce_mod_char; decide⟩

private theorem prime_26687 : Nat.Prime 26687 := by
  refine primeOfLucasCertificate 26687 5 [(2, 1), (11, 1), (1213, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1213, by reduce_mod_char; decide⟩

private theorem prime_27277 : Nat.Prime 27277 := by
  refine primeOfLucasCertificate 27277 6 [(2, 2), (3, 1), (2273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2273, by reduce_mod_char; decide⟩

private theorem prime_27437 : Nat.Prime 27437 := by
  refine primeOfLucasCertificate 27437 2 [(2, 2), (19, 3)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_27751 : Nat.Prime 27751 := by
  refine primeOfLucasCertificate 27751 3 [(2, 1), (3, 1), (5, 3), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_29989 : Nat.Prime 29989 := by
  refine primeOfLucasCertificate 29989 2 [(2, 2), (3, 2), (7, 2), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_30313 : Nat.Prime 30313 := by
  refine primeOfLucasCertificate 30313 5 [(2, 3), (3, 2), (421, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_421, by reduce_mod_char; decide⟩

private theorem prime_32027 : Nat.Prime 32027 := by
  refine primeOfLucasCertificate 32027 2 [(2, 1), (67, 1), (239, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_239, by reduce_mod_char; decide⟩

private theorem prime_33107 : Nat.Prime 33107 := by
  refine primeOfLucasCertificate 33107 2 [(2, 1), (16553, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_16553, by reduce_mod_char; decide⟩

private theorem prime_33613 : Nat.Prime 33613 := by
  refine primeOfLucasCertificate 33613 5 [(2, 2), (3, 1), (2801, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2801, by reduce_mod_char; decide⟩

private theorem prime_33941 : Nat.Prime 33941 := by
  refine primeOfLucasCertificate 33941 2 [(2, 2), (5, 1), (1697, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1697, by reduce_mod_char; decide⟩

private theorem prime_34283 : Nat.Prime 34283 := by
  refine primeOfLucasCertificate 34283 2 [(2, 1), (61, 1), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_34487 : Nat.Prime 34487 := by
  refine primeOfLucasCertificate 34487 5 [(2, 1), (43, 1), (401, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_401, by reduce_mod_char; decide⟩

private theorem prime_36943 : Nat.Prime 36943 := by
  refine primeOfLucasCertificate 36943 3 [(2, 1), (3, 1), (47, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_39359 : Nat.Prime 39359 := by
  refine primeOfLucasCertificate 39359 11 [(2, 1), (11, 1), (1789, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1789, by reduce_mod_char; decide⟩

private theorem prime_39461 : Nat.Prime 39461 := by
  refine primeOfLucasCertificate 39461 2 [(2, 2), (5, 1), (1973, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1973, by reduce_mod_char; decide⟩

private theorem prime_41669 : Nat.Prime 41669 := by
  refine primeOfLucasCertificate 41669 2 [(2, 2), (11, 1), (947, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_947, by reduce_mod_char; decide⟩

private theorem prime_41911 : Nat.Prime 41911 := by
  refine primeOfLucasCertificate 41911 3 [(2, 1), (3, 1), (5, 1), (11, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_42169 : Nat.Prime 42169 := by
  refine primeOfLucasCertificate 42169 11 [(2, 3), (3, 1), (7, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_42221 : Nat.Prime 42221 := by
  refine primeOfLucasCertificate 42221 2 [(2, 2), (5, 1), (2111, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2111, by reduce_mod_char; decide⟩

private theorem prime_44059 : Nat.Prime 44059 := by
  refine primeOfLucasCertificate 44059 2 [(2, 1), (3, 1), (7, 1), (1049, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1049, by reduce_mod_char; decide⟩

private theorem prime_44987 : Nat.Prime 44987 := by
  refine primeOfLucasCertificate 44987 2 [(2, 1), (83, 1), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_47881 : Nat.Prime 47881 := by
  refine primeOfLucasCertificate 47881 29 [(2, 3), (3, 2), (5, 1), (7, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_51593 : Nat.Prime 51593 := by
  refine primeOfLucasCertificate 51593 3 [(2, 3), (6449, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_6449, by reduce_mod_char; decide⟩

private theorem prime_51817 : Nat.Prime 51817 := by
  refine primeOfLucasCertificate 51817 10 [(2, 3), (3, 1), (17, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_52259 : Nat.Prime 52259 := by
  refine primeOfLucasCertificate 52259 2 [(2, 1), (17, 1), (29, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_53101 : Nat.Prime 53101 := by
  refine primeOfLucasCertificate 53101 2 [(2, 2), (3, 2), (5, 2), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_55717 : Nat.Prime 55717 := by
  refine primeOfLucasCertificate 55717 2 [(2, 2), (3, 1), (4643, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_4643, by reduce_mod_char; decide⟩

private theorem prime_58733 : Nat.Prime 58733 := by
  refine primeOfLucasCertificate 58733 2 [(2, 2), (14683, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_14683, by reduce_mod_char; decide⟩

private theorem prime_59183 : Nat.Prime 59183 := by
  refine primeOfLucasCertificate 59183 5 [(2, 1), (127, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_67061 : Nat.Prime 67061 := by
  refine primeOfLucasCertificate 67061 2 [(2, 2), (5, 1), (7, 1), (479, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_479, by reduce_mod_char; decide⟩

private theorem prime_67883 : Nat.Prime 67883 := by
  refine primeOfLucasCertificate 67883 2 [(2, 1), (33941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_33941, by reduce_mod_char; decide⟩

private theorem prime_68279 : Nat.Prime 68279 := by
  refine primeOfLucasCertificate 68279 7 [(2, 1), (7, 1), (4877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_4877, by reduce_mod_char; decide⟩

private theorem prime_68903 : Nat.Prime 68903 := by
  refine primeOfLucasCertificate 68903 5 [(2, 1), (47, 1), (733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_733, by reduce_mod_char; decide⟩

private theorem prime_69061 : Nat.Prime 69061 := by
  refine primeOfLucasCertificate 69061 2 [(2, 2), (3, 1), (5, 1), (1151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1151, by reduce_mod_char; decide⟩

private theorem prime_70571 : Nat.Prime 70571 := by
  refine primeOfLucasCertificate 70571 2 [(2, 1), (5, 1), (7057, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7057, by reduce_mod_char; decide⟩

private theorem prime_82039 : Nat.Prime 82039 := by
  refine primeOfLucasCertificate 82039 15 [(2, 1), (3, 1), (11, 2), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_83063 : Nat.Prime 83063 := by
  refine primeOfLucasCertificate 83063 5 [(2, 1), (7, 1), (17, 1), (349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩

private theorem prime_83339 : Nat.Prime 83339 := by
  refine primeOfLucasCertificate 83339 2 [(2, 1), (41669, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41669, by reduce_mod_char; decide⟩

private theorem prime_83407 : Nat.Prime 83407 := by
  refine primeOfLucasCertificate 83407 5 [(2, 1), (3, 1), (13901, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13901, by reduce_mod_char; decide⟩

private theorem prime_84131 : Nat.Prime 84131 := by
  refine primeOfLucasCertificate 84131 2 [(2, 1), (5, 1), (47, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_84443 : Nat.Prime 84443 := by
  refine primeOfLucasCertificate 84443 2 [(2, 1), (42221, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_42221, by reduce_mod_char; decide⟩

private theorem prime_85363 : Nat.Prime 85363 := by
  refine primeOfLucasCertificate 85363 3 [(2, 1), (3, 1), (41, 1), (347, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_347, by reduce_mod_char; decide⟩

private theorem prime_92119 : Nat.Prime 92119 := by
  refine primeOfLucasCertificate 92119 3 [(2, 1), (3, 1), (13, 1), (1181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1181, by reduce_mod_char; decide⟩

private theorem prime_99083 : Nat.Prime 99083 := by
  refine primeOfLucasCertificate 99083 2 [(2, 1), (107, 1), (463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_463, by reduce_mod_char; decide⟩

private theorem prime_103613 : Nat.Prime 103613 := by
  refine primeOfLucasCertificate 103613 2 [(2, 2), (25903, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_25903, by reduce_mod_char; decide⟩

private theorem prime_104323 : Nat.Prime 104323 := by
  refine primeOfLucasCertificate 104323 5 [(2, 1), (3, 1), (17387, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17387, by reduce_mod_char; decide⟩

private theorem prime_107033 : Nat.Prime 107033 := by
  refine primeOfLucasCertificate 107033 3 [(2, 3), (17, 1), (787, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_787, by reduce_mod_char; decide⟩

private theorem prime_115363 : Nat.Prime 115363 := by
  refine primeOfLucasCertificate 115363 3 [(2, 1), (3, 2), (13, 1), (17, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_128413 : Nat.Prime 128413 := by
  refine primeOfLucasCertificate 128413 2 [(2, 2), (3, 3), (29, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_136559 : Nat.Prime 136559 := by
  refine primeOfLucasCertificate 136559 11 [(2, 1), (68279, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_68279, by reduce_mod_char; decide⟩

private theorem prime_138007 : Nat.Prime 138007 := by
  refine primeOfLucasCertificate 138007 3 [(2, 1), (3, 2), (11, 1), (17, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_138869 : Nat.Prime 138869 := by
  refine primeOfLucasCertificate 138869 2 [(2, 2), (149, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_153151 : Nat.Prime 153151 := by
  refine primeOfLucasCertificate 153151 3 [(2, 1), (3, 1), (5, 2), (1021, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1021, by reduce_mod_char; decide⟩

private theorem prime_157393 : Nat.Prime 157393 := by
  refine primeOfLucasCertificate 157393 5 [(2, 4), (3, 2), (1093, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1093, by reduce_mod_char; decide⟩

private theorem prime_159793 : Nat.Prime 159793 := by
  refine primeOfLucasCertificate 159793 5 [(2, 4), (3, 1), (3329, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_3329, by reduce_mod_char; decide⟩

private theorem prime_160483 : Nat.Prime 160483 := by
  refine primeOfLucasCertificate 160483 3 [(2, 1), (3, 1), (7, 1), (3821, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3821, by reduce_mod_char; decide⟩

private theorem prime_174737 : Nat.Prime 174737 := by
  refine primeOfLucasCertificate 174737 3 [(2, 4), (67, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_175103 : Nat.Prime 175103 := by
  refine primeOfLucasCertificate 175103 5 [(2, 1), (29, 1), (3019, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_3019, by reduce_mod_char; decide⟩

private theorem prime_175979 : Nat.Prime 175979 := by
  refine primeOfLucasCertificate 175979 2 [(2, 1), (11, 1), (19, 1), (421, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_421, by reduce_mod_char; decide⟩

private theorem prime_179099 : Nat.Prime 179099 := by
  refine primeOfLucasCertificate 179099 2 [(2, 1), (149, 1), (601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩
  · exact ⟨prime_601, by reduce_mod_char; decide⟩

private theorem prime_179693 : Nat.Prime 179693 := by
  refine primeOfLucasCertificate 179693 2 [(2, 2), (167, 1), (269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩

private theorem prime_204371 : Nat.Prime 204371 := by
  refine primeOfLucasCertificate 204371 2 [(2, 1), (5, 1), (107, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_206033 : Nat.Prime 206033 := by
  refine primeOfLucasCertificate 206033 3 [(2, 4), (79, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_206923 : Nat.Prime 206923 := by
  refine primeOfLucasCertificate 206923 3 [(2, 1), (3, 1), (34487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_34487, by reduce_mod_char; decide⟩

private theorem prime_207269 : Nat.Prime 207269 := by
  refine primeOfLucasCertificate 207269 2 [(2, 2), (51817, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_51817, by reduce_mod_char; decide⟩

private theorem prime_211151 : Nat.Prime 211151 := by
  refine primeOfLucasCertificate 211151 13 [(2, 1), (5, 2), (41, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_211801 : Nat.Prime 211801 := by
  refine primeOfLucasCertificate 211801 13 [(2, 3), (3, 1), (5, 2), (353, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_353, by reduce_mod_char; decide⟩

private theorem prime_211889 : Nat.Prime 211889 := by
  refine primeOfLucasCertificate 211889 3 [(2, 4), (17, 1), (19, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_212969 : Nat.Prime 212969 := by
  refine primeOfLucasCertificate 212969 3 [(2, 3), (7, 1), (3803, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3803, by reduce_mod_char; decide⟩

private theorem prime_244429 : Nat.Prime 244429 := by
  refine primeOfLucasCertificate 244429 6 [(2, 2), (3, 1), (20369, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_20369, by reduce_mod_char; decide⟩

private theorem prime_246217 : Nat.Prime 246217 := by
  refine primeOfLucasCertificate 246217 5 [(2, 3), (3, 1), (10259, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_10259, by reduce_mod_char; decide⟩

private theorem prime_255253 : Nat.Prime 255253 := by
  refine primeOfLucasCertificate 255253 5 [(2, 2), (3, 1), (89, 1), (239, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_239, by reduce_mod_char; decide⟩

private theorem prime_256561 : Nat.Prime 256561 := by
  refine primeOfLucasCertificate 256561 13 [(2, 4), (3, 1), (5, 1), (1069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1069, by reduce_mod_char; decide⟩

private theorem prime_305351 : Nat.Prime 305351 := by
  refine primeOfLucasCertificate 305351 7 [(2, 1), (5, 2), (31, 1), (197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩

private theorem prime_308219 : Nat.Prime 308219 := by
  refine primeOfLucasCertificate 308219 2 [(2, 1), (19, 1), (8111, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_8111, by reduce_mod_char; decide⟩

private theorem prime_313619 : Nat.Prime 313619 := by
  refine primeOfLucasCertificate 313619 2 [(2, 1), (233, 1), (673, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩
  · exact ⟨prime_673, by reduce_mod_char; decide⟩

private theorem prime_313679 : Nat.Prime 313679 := by
  refine primeOfLucasCertificate 313679 7 [(2, 1), (47, 2), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_318347 : Nat.Prime 318347 := by
  refine primeOfLucasCertificate 318347 5 [(2, 1), (7, 1), (22739, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_22739, by reduce_mod_char; decide⟩

private theorem prime_407633 : Nat.Prime 407633 := by
  refine primeOfLucasCertificate 407633 3 [(2, 4), (73, 1), (349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩

private theorem prime_407893 : Nat.Prime 407893 := by
  refine primeOfLucasCertificate 407893 2 [(2, 2), (3, 1), (19, 1), (1789, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_1789, by reduce_mod_char; decide⟩

private theorem prime_408743 : Nat.Prime 408743 := by
  refine primeOfLucasCertificate 408743 5 [(2, 1), (204371, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_204371, by reduce_mod_char; decide⟩

private theorem prime_411641 : Nat.Prime 411641 := by
  refine primeOfLucasCertificate 411641 7 [(2, 3), (5, 1), (41, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_412067 : Nat.Prime 412067 := by
  refine primeOfLucasCertificate 412067 2 [(2, 1), (206033, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_206033, by reduce_mod_char; decide⟩

private theorem prime_412831 : Nat.Prime 412831 := by
  refine primeOfLucasCertificate 412831 3 [(2, 1), (3, 3), (5, 1), (11, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_414367 : Nat.Prime 414367 := by
  refine primeOfLucasCertificate 414367 5 [(2, 1), (3, 1), (69061, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_69061, by reduce_mod_char; decide⟩

private theorem prime_415141 : Nat.Prime 415141 := by
  refine primeOfLucasCertificate 415141 6 [(2, 2), (3, 1), (5, 1), (11, 1), (17, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_417293 : Nat.Prime 417293 := by
  refine primeOfLucasCertificate 417293 2 [(2, 2), (104323, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_104323, by reduce_mod_char; decide⟩

private theorem prime_421433 : Nat.Prime 421433 := by
  refine primeOfLucasCertificate 421433 3 [(2, 3), (11, 1), (4789, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_4789, by reduce_mod_char; decide⟩

private theorem prime_422911 : Nat.Prime 422911 := by
  refine primeOfLucasCertificate 422911 3 [(2, 1), (3, 2), (5, 1), (37, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_423427 : Nat.Prime 423427 := by
  refine primeOfLucasCertificate 423427 5 [(2, 1), (3, 1), (70571, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_70571, by reduce_mod_char; decide⟩

private theorem prime_425333 : Nat.Prime 425333 := by
  refine primeOfLucasCertificate 425333 2 [(2, 2), (113, 1), (941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_941, by reduce_mod_char; decide⟩

private theorem prime_425681 : Nat.Prime 425681 := by
  refine primeOfLucasCertificate 425681 3 [(2, 4), (5, 1), (17, 1), (313, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_313, by reduce_mod_char; decide⟩

private theorem prime_428221 : Nat.Prime 428221 := by
  refine primeOfLucasCertificate 428221 2 [(2, 2), (3, 3), (5, 1), (13, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_429971 : Nat.Prime 429971 := by
  refine primeOfLucasCertificate 429971 2 [(2, 1), (5, 1), (19, 1), (31, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_619117 : Nat.Prime 619117 := by
  refine primeOfLucasCertificate 619117 2 [(2, 2), (3, 1), (51593, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_51593, by reduce_mod_char; decide⟩

private theorem prime_621679 : Nat.Prime 621679 := by
  refine primeOfLucasCertificate 621679 7 [(2, 1), (3, 1), (103613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103613, by reduce_mod_char; decide⟩

private theorem prime_623617 : Nat.Prime 623617 := by
  refine primeOfLucasCertificate 623617 10 [(2, 10), (3, 1), (7, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_627619 : Nat.Prime 627619 := by
  refine primeOfLucasCertificate 627619 2 [(2, 1), (3, 1), (29, 1), (3607, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_3607, by reduce_mod_char; decide⟩

private theorem prime_637601 : Nat.Prime 637601 := by
  refine primeOfLucasCertificate 637601 3 [(2, 5), (5, 2), (797, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_797, by reduce_mod_char; decide⟩

private theorem prime_638263 : Nat.Prime 638263 := by
  refine primeOfLucasCertificate 638263 5 [(2, 1), (3, 2), (59, 1), (601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_601, by reduce_mod_char; decide⟩

private theorem prime_639959 : Nat.Prime 639959 := by
  refine primeOfLucasCertificate 639959 11 [(2, 1), (11, 1), (19, 1), (1531, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_1531, by reduce_mod_char; decide⟩

private theorem prime_1221641 : Nat.Prime 1221641 := by
  refine primeOfLucasCertificate 1221641 13 [(2, 3), (5, 1), (7, 1), (4363, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_4363, by reduce_mod_char; decide⟩

private theorem prime_1223921 : Nat.Prime 1223921 := by
  refine primeOfLucasCertificate 1223921 3 [(2, 4), (5, 1), (15299, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_15299, by reduce_mod_char; decide⟩

private theorem prime_1226741 : Nat.Prime 1226741 := by
  refine primeOfLucasCertificate 1226741 3 [(2, 2), (5, 1), (83, 1), (739, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_739, by reduce_mod_char; decide⟩

private theorem prime_1230329 : Nat.Prime 1230329 := by
  refine primeOfLucasCertificate 1230329 3 [(2, 3), (11, 2), (31, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_1233653 : Nat.Prime 1233653 := by
  refine primeOfLucasCertificate 1233653 2 [(2, 2), (7, 1), (44059, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_44059, by reduce_mod_char; decide⟩

private theorem prime_1239239 : Nat.Prime 1239239 := by
  refine primeOfLucasCertificate 1239239 11 [(2, 1), (7, 1), (11, 1), (13, 1), (619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_619, by reduce_mod_char; decide⟩

private theorem prime_1249301 : Nat.Prime 1249301 := by
  refine primeOfLucasCertificate 1249301 2 [(2, 2), (5, 2), (13, 1), (31, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1262753 : Nat.Prime 1262753 := by
  refine primeOfLucasCertificate 1262753 3 [(2, 5), (39461, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_39461, by reduce_mod_char; decide⟩

private theorem prime_1271069 : Nat.Prime 1271069 := by
  refine primeOfLucasCertificate 1271069 2 [(2, 2), (47, 1), (6761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_6761, by reduce_mod_char; decide⟩

private theorem prime_1275203 : Nat.Prime 1275203 := by
  refine primeOfLucasCertificate 1275203 2 [(2, 1), (637601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_637601, by reduce_mod_char; decide⟩

private theorem prime_1279919 : Nat.Prime 1279919 := by
  refine primeOfLucasCertificate 1279919 7 [(2, 1), (639959, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_639959, by reduce_mod_char; decide⟩

private theorem prime_1284131 : Nat.Prime 1284131 := by
  refine primeOfLucasCertificate 1284131 2 [(2, 1), (5, 1), (128413, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_128413, by reduce_mod_char; decide⟩

private theorem prime_1285451 : Nat.Prime 1285451 := by
  refine primeOfLucasCertificate 1285451 2 [(2, 1), (5, 2), (47, 1), (547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_547, by reduce_mod_char; decide⟩

private theorem prime_2435203 : Nat.Prime 2435203 := by
  refine primeOfLucasCertificate 2435203 2 [(2, 1), (3, 2), (7, 2), (11, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_2435711 : Nat.Prime 2435711 := by
  refine primeOfLucasCertificate 2435711 11 [(2, 1), (5, 1), (29, 1), (37, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_2436211 : Nat.Prime 2436211 := by
  refine primeOfLucasCertificate 2436211 2 [(2, 1), (3, 3), (5, 1), (7, 1), (1289, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1289, by reduce_mod_char; decide⟩

private theorem prime_2436719 : Nat.Prime 2436719 := by
  refine primeOfLucasCertificate 2436719 17 [(2, 1), (349, 1), (3491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩
  · exact ⟨prime_3491, by reduce_mod_char; decide⟩

private theorem prime_2437223 : Nat.Prime 2437223 := by
  refine primeOfLucasCertificate 2437223 5 [(2, 1), (17, 1), (97, 1), (739, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_739, by reduce_mod_char; decide⟩

private theorem prime_2437741 : Nat.Prime 2437741 := by
  refine primeOfLucasCertificate 2437741 6 [(2, 2), (3, 2), (5, 1), (29, 1), (467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_467, by reduce_mod_char; decide⟩

private theorem prime_2438239 : Nat.Prime 2438239 := by
  refine primeOfLucasCertificate 2438239 3 [(2, 1), (3, 1), (11, 1), (36943, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_36943, by reduce_mod_char; decide⟩

private theorem prime_2438717 : Nat.Prime 2438717 := by
  refine primeOfLucasCertificate 2438717 2 [(2, 2), (7, 1), (251, 1), (347, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩
  · exact ⟨prime_347, by reduce_mod_char; decide⟩

private theorem prime_2439221 : Nat.Prime 2439221 := by
  refine primeOfLucasCertificate 2439221 2 [(2, 2), (5, 1), (7, 2), (19, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_2439739 : Nat.Prime 2439739 := by
  refine primeOfLucasCertificate 2439739 2 [(2, 1), (3, 2), (7, 1), (17, 2), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_2440259 : Nat.Prime 2440259 := by
  refine primeOfLucasCertificate 2440259 2 [(2, 1), (31, 1), (39359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_39359, by reduce_mod_char; decide⟩

private theorem prime_2440751 : Nat.Prime 2440751 := by
  refine primeOfLucasCertificate 2440751 17 [(2, 1), (5, 3), (13, 1), (751, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_751, by reduce_mod_char; decide⟩

private theorem prime_2441269 : Nat.Prime 2441269 := by
  refine primeOfLucasCertificate 2441269 6 [(2, 2), (3, 2), (17, 1), (3989, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3989, by reduce_mod_char; decide⟩

private theorem prime_2441779 : Nat.Prime 2441779 := by
  refine primeOfLucasCertificate 2441779 3 [(2, 1), (3, 1), (17, 1), (37, 1), (647, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_647, by reduce_mod_char; decide⟩

private theorem prime_2442289 : Nat.Prime 2442289 := by
  refine primeOfLucasCertificate 2442289 19 [(2, 4), (3, 1), (17, 1), (41, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_2442809 : Nat.Prime 2442809 := by
  refine primeOfLucasCertificate 2442809 3 [(2, 3), (305351, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_305351, by reduce_mod_char; decide⟩

private theorem prime_2443283 : Nat.Prime 2443283 := by
  refine primeOfLucasCertificate 2443283 2 [(2, 1), (1221641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1221641, by reduce_mod_char; decide⟩

private theorem prime_2443789 : Nat.Prime 2443789 := by
  refine primeOfLucasCertificate 2443789 2 [(2, 2), (3, 2), (67883, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_67883, by reduce_mod_char; decide⟩

private theorem prime_2444291 : Nat.Prime 2444291 := by
  refine primeOfLucasCertificate 2444291 6 [(2, 1), (5, 1), (244429, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_244429, by reduce_mod_char; decide⟩

private theorem prime_2444809 : Nat.Prime 2444809 := by
  refine primeOfLucasCertificate 2444809 19 [(2, 3), (3, 1), (23, 1), (43, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_2445301 : Nat.Prime 2445301 := by
  refine primeOfLucasCertificate 2445301 10 [(2, 2), (3, 2), (5, 2), (11, 1), (13, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_2445799 : Nat.Prime 2445799 := by
  refine primeOfLucasCertificate 2445799 6 [(2, 1), (3, 1), (407633, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_407633, by reduce_mod_char; decide⟩

private theorem prime_2446319 : Nat.Prime 2446319 := by
  refine primeOfLucasCertificate 2446319 13 [(2, 1), (7, 1), (174737, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_174737, by reduce_mod_char; decide⟩

private theorem prime_2446841 : Nat.Prime 2446841 := by
  refine primeOfLucasCertificate 2446841 6 [(2, 3), (5, 1), (11, 1), (67, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_2447359 : Nat.Prime 2447359 := by
  refine primeOfLucasCertificate 2447359 3 [(2, 1), (3, 1), (407893, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_407893, by reduce_mod_char; decide⟩

private theorem prime_2447843 : Nat.Prime 2447843 := by
  refine primeOfLucasCertificate 2447843 2 [(2, 1), (1223921, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1223921, by reduce_mod_char; decide⟩

private theorem prime_2448361 : Nat.Prime 2448361 := by
  refine primeOfLucasCertificate 2448361 13 [(2, 3), (3, 3), (5, 1), (2267, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2267, by reduce_mod_char; decide⟩

private theorem prime_2448883 : Nat.Prime 2448883 := by
  refine primeOfLucasCertificate 2448883 2 [(2, 1), (3, 2), (37, 1), (3677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_3677, by reduce_mod_char; decide⟩

private theorem prime_2449399 : Nat.Prime 2449399 := by
  refine primeOfLucasCertificate 2449399 15 [(2, 1), (3, 1), (7, 1), (29, 1), (2011, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_2011, by reduce_mod_char; decide⟩

private theorem prime_2449919 : Nat.Prime 2449919 := by
  refine primeOfLucasCertificate 2449919 31 [(2, 1), (37, 1), (33107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_33107, by reduce_mod_char; decide⟩

private theorem prime_2450417 : Nat.Prime 2450417 := by
  refine primeOfLucasCertificate 2450417 3 [(2, 4), (153151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_153151, by reduce_mod_char; decide⟩

private theorem prime_2450933 : Nat.Prime 2450933 := by
  refine primeOfLucasCertificate 2450933 2 [(2, 2), (11, 1), (53, 1), (1051, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_1051, by reduce_mod_char; decide⟩

private theorem prime_2451443 : Nat.Prime 2451443 := by
  refine primeOfLucasCertificate 2451443 2 [(2, 1), (7, 1), (175103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_175103, by reduce_mod_char; decide⟩

private theorem prime_2451947 : Nat.Prime 2451947 := by
  refine primeOfLucasCertificate 2451947 6 [(2, 1), (7, 1), (43, 1), (4073, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_4073, by reduce_mod_char; decide⟩

private theorem prime_2452459 : Nat.Prime 2452459 := by
  refine primeOfLucasCertificate 2452459 2 [(2, 1), (3, 1), (408743, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_408743, by reduce_mod_char; decide⟩

private theorem prime_2452963 : Nat.Prime 2452963 := by
  refine primeOfLucasCertificate 2452963 2 [(2, 1), (3, 1), (227, 1), (1801, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩
  · exact ⟨prime_1801, by reduce_mod_char; decide⟩

private theorem prime_2453483 : Nat.Prime 2453483 := by
  refine primeOfLucasCertificate 2453483 2 [(2, 1), (1226741, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1226741, by reduce_mod_char; decide⟩

private theorem prime_2453999 : Nat.Prime 2453999 := by
  refine primeOfLucasCertificate 2453999 7 [(2, 1), (181, 1), (6779, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩
  · exact ⟨prime_6779, by reduce_mod_char; decide⟩

private theorem prime_2454503 : Nat.Prime 2454503 := by
  refine primeOfLucasCertificate 2454503 5 [(2, 1), (29, 1), (101, 1), (419, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_419, by reduce_mod_char; decide⟩

private theorem prime_2455003 : Nat.Prime 2455003 := by
  refine primeOfLucasCertificate 2455003 2 [(2, 1), (3, 3), (11, 1), (4133, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_4133, by reduce_mod_char; decide⟩

private theorem prime_2455513 : Nat.Prime 2455513 := by
  refine primeOfLucasCertificate 2455513 10 [(2, 3), (3, 1), (101, 1), (1013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_1013, by reduce_mod_char; decide⟩

private theorem prime_2456033 : Nat.Prime 2456033 := by
  refine primeOfLucasCertificate 2456033 3 [(2, 5), (23, 1), (47, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_2456539 : Nat.Prime 2456539 := by
  refine primeOfLucasCertificate 2456539 2 [(2, 1), (3, 1), (7, 1), (23, 1), (2543, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_2543, by reduce_mod_char; decide⟩

private theorem prime_2457047 : Nat.Prime 2457047 := by
  refine primeOfLucasCertificate 2457047 5 [(2, 1), (269, 1), (4567, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩
  · exact ⟨prime_4567, by reduce_mod_char; decide⟩

private theorem prime_2457569 : Nat.Prime 2457569 := by
  refine primeOfLucasCertificate 2457569 3 [(2, 5), (61, 1), (1259, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_1259, by reduce_mod_char; decide⟩

private theorem prime_2458063 : Nat.Prime 2458063 := by
  refine primeOfLucasCertificate 2458063 3 [(2, 1), (3, 2), (136559, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_136559, by reduce_mod_char; decide⟩

private theorem prime_2458583 : Nat.Prime 2458583 := by
  refine primeOfLucasCertificate 2458583 5 [(2, 1), (7, 1), (151, 1), (1163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩
  · exact ⟨prime_1163, by reduce_mod_char; decide⟩

private theorem prime_2459099 : Nat.Prime 2459099 := by
  refine primeOfLucasCertificate 2459099 2 [(2, 1), (41, 1), (29989, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_29989, by reduce_mod_char; decide⟩

private theorem prime_2459621 : Nat.Prime 2459621 := by
  refine primeOfLucasCertificate 2459621 7 [(2, 2), (5, 1), (23, 1), (5347, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_5347, by reduce_mod_char; decide⟩

private theorem prime_2460137 : Nat.Prime 2460137 := by
  refine primeOfLucasCertificate 2460137 3 [(2, 3), (7, 1), (197, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_2460659 : Nat.Prime 2460659 := by
  refine primeOfLucasCertificate 2460659 2 [(2, 1), (1230329, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1230329, by reduce_mod_char; decide⟩

private theorem prime_2461171 : Nat.Prime 2461171 := by
  refine primeOfLucasCertificate 2461171 13 [(2, 1), (3, 1), (5, 1), (82039, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_82039, by reduce_mod_char; decide⟩

private theorem prime_2461649 : Nat.Prime 2461649 := by
  refine primeOfLucasCertificate 2461649 3 [(2, 4), (7, 1), (31, 1), (709, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_709, by reduce_mod_char; decide⟩

private theorem prime_2462171 : Nat.Prime 2462171 := by
  refine primeOfLucasCertificate 2462171 2 [(2, 1), (5, 1), (246217, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_246217, by reduce_mod_char; decide⟩

private theorem prime_2462689 : Nat.Prime 2462689 := by
  refine primeOfLucasCertificate 2462689 7 [(2, 5), (3, 2), (17, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_2463211 : Nat.Prime 2463211 := by
  refine primeOfLucasCertificate 2463211 2 [(2, 1), (3, 4), (5, 1), (3041, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3041, by reduce_mod_char; decide⟩

private theorem prime_2463707 : Nat.Prime 2463707 := by
  refine primeOfLucasCertificate 2463707 2 [(2, 1), (7, 1), (175979, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_175979, by reduce_mod_char; decide⟩

private theorem prime_2464213 : Nat.Prime 2464213 := by
  refine primeOfLucasCertificate 2464213 7 [(2, 2), (3, 1), (173, 1), (1187, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩
  · exact ⟨prime_1187, by reduce_mod_char; decide⟩

private theorem prime_2464733 : Nat.Prime 2464733 := by
  refine primeOfLucasCertificate 2464733 2 [(2, 2), (719, 1), (857, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_719, by reduce_mod_char; decide⟩
  · exact ⟨prime_857, by reduce_mod_char; decide⟩

private theorem prime_2465251 : Nat.Prime 2465251 := by
  refine primeOfLucasCertificate 2465251 2 [(2, 1), (3, 1), (5, 3), (19, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_2465753 : Nat.Prime 2465753 := by
  refine primeOfLucasCertificate 2465753 3 [(2, 3), (308219, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_308219, by reduce_mod_char; decide⟩

private theorem prime_2466271 : Nat.Prime 2466271 := by
  refine primeOfLucasCertificate 2466271 3 [(2, 1), (3, 2), (5, 1), (67, 1), (409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_409, by reduce_mod_char; decide⟩

private theorem prime_2466787 : Nat.Prime 2466787 := by
  refine primeOfLucasCertificate 2466787 2 [(2, 1), (3, 1), (7, 1), (58733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_58733, by reduce_mod_char; decide⟩

private theorem prime_2467307 : Nat.Prime 2467307 := by
  refine primeOfLucasCertificate 2467307 2 [(2, 1), (1233653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1233653, by reduce_mod_char; decide⟩

private theorem prime_2467783 : Nat.Prime 2467783 := by
  refine primeOfLucasCertificate 2467783 5 [(2, 1), (3, 2), (47, 1), (2917, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_2917, by reduce_mod_char; decide⟩

private theorem prime_2468303 : Nat.Prime 2468303 := by
  refine primeOfLucasCertificate 2468303 5 [(2, 1), (131, 1), (9421, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩
  · exact ⟨prime_9421, by reduce_mod_char; decide⟩

private theorem prime_2468821 : Nat.Prime 2468821 := by
  refine primeOfLucasCertificate 2468821 2 [(2, 2), (3, 1), (5, 1), (23, 1), (1789, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_1789, by reduce_mod_char; decide⟩

private theorem prime_2469331 : Nat.Prime 2469331 := by
  refine primeOfLucasCertificate 2469331 3 [(2, 1), (3, 2), (5, 1), (27437, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_27437, by reduce_mod_char; decide⟩

private theorem prime_2469847 : Nat.Prime 2469847 := by
  refine primeOfLucasCertificate 2469847 3 [(2, 1), (3, 1), (411641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_411641, by reduce_mod_char; decide⟩

private theorem prime_2470339 : Nat.Prime 2470339 := by
  refine primeOfLucasCertificate 2470339 3 [(2, 1), (3, 5), (13, 1), (17, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_2470859 : Nat.Prime 2470859 := by
  refine primeOfLucasCertificate 2470859 2 [(2, 1), (13, 1), (29, 2), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_2471383 : Nat.Prime 2471383 := by
  refine primeOfLucasCertificate 2471383 3 [(2, 1), (3, 2), (31, 1), (43, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_2471899 : Nat.Prime 2471899 := by
  refine primeOfLucasCertificate 2471899 11 [(2, 1), (3, 1), (11, 1), (13, 1), (43, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_2472403 : Nat.Prime 2472403 := by
  refine primeOfLucasCertificate 2472403 13 [(2, 1), (3, 1), (412067, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_412067, by reduce_mod_char; decide⟩

private theorem prime_2472919 : Nat.Prime 2472919 := by
  refine primeOfLucasCertificate 2472919 3 [(2, 1), (3, 1), (7, 1), (97, 1), (607, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_607, by reduce_mod_char; decide⟩

private theorem prime_2473441 : Nat.Prime 2473441 := by
  refine primeOfLucasCertificate 2473441 7 [(2, 5), (3, 1), (5, 1), (5153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5153, by reduce_mod_char; decide⟩

private theorem prime_2473963 : Nat.Prime 2473963 := by
  refine primeOfLucasCertificate 2473963 3 [(2, 1), (3, 1), (43, 2), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_2474431 : Nat.Prime 2474431 := by
  refine primeOfLucasCertificate 2474431 7 [(2, 1), (3, 1), (5, 1), (7, 1), (11783, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11783, by reduce_mod_char; decide⟩

private theorem prime_2474939 : Nat.Prime 2474939 := by
  refine primeOfLucasCertificate 2474939 2 [(2, 1), (23, 1), (173, 1), (311, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩
  · exact ⟨prime_311, by reduce_mod_char; decide⟩

private theorem prime_2475439 : Nat.Prime 2475439 := by
  refine primeOfLucasCertificate 2475439 6 [(2, 1), (3, 1), (7, 1), (17, 1), (3467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3467, by reduce_mod_char; decide⟩

private theorem prime_2475961 : Nat.Prime 2475961 := by
  refine primeOfLucasCertificate 2475961 21 [(2, 3), (3, 1), (5, 1), (47, 1), (439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩

private theorem prime_2476469 : Nat.Prime 2476469 := by
  refine primeOfLucasCertificate 2476469 2 [(2, 2), (619117, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_619117, by reduce_mod_char; decide⟩

private theorem prime_2476987 : Nat.Prime 2476987 := by
  refine primeOfLucasCertificate 2476987 2 [(2, 1), (3, 1), (412831, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_412831, by reduce_mod_char; decide⟩

private theorem prime_2477471 : Nat.Prime 2477471 := by
  refine primeOfLucasCertificate 2477471 17 [(2, 1), (5, 1), (29, 1), (8543, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_8543, by reduce_mod_char; decide⟩

private theorem prime_2477987 : Nat.Prime 2477987 := by
  refine primeOfLucasCertificate 2477987 2 [(2, 1), (7, 1), (263, 1), (673, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩
  · exact ⟨prime_673, by reduce_mod_char; decide⟩

private theorem prime_2478479 : Nat.Prime 2478479 := by
  refine primeOfLucasCertificate 2478479 11 [(2, 1), (1239239, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1239239, by reduce_mod_char; decide⟩

private theorem prime_2478997 : Nat.Prime 2478997 := by
  refine primeOfLucasCertificate 2478997 6 [(2, 2), (3, 2), (13, 1), (5297, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_5297, by reduce_mod_char; decide⟩

private theorem prime_2479513 : Nat.Prime 2479513 := by
  refine primeOfLucasCertificate 2479513 17 [(2, 3), (3, 1), (7, 1), (14759, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_14759, by reduce_mod_char; decide⟩

private theorem prime_2480003 : Nat.Prime 2480003 := by
  refine primeOfLucasCertificate 2480003 6 [(2, 1), (7, 1), (47, 1), (3769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_3769, by reduce_mod_char; decide⟩

private theorem prime_2480509 : Nat.Prime 2480509 := by
  refine primeOfLucasCertificate 2480509 2 [(2, 2), (3, 2), (68903, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_68903, by reduce_mod_char; decide⟩

private theorem prime_2481029 : Nat.Prime 2481029 := by
  refine primeOfLucasCertificate 2481029 2 [(2, 2), (11, 1), (113, 1), (499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_499, by reduce_mod_char; decide⟩

private theorem prime_2481517 : Nat.Prime 2481517 := by
  refine primeOfLucasCertificate 2481517 2 [(2, 2), (3, 6), (23, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_2482033 : Nat.Prime 2482033 := by
  refine primeOfLucasCertificate 2482033 13 [(2, 4), (3, 1), (7, 1), (83, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_2482553 : Nat.Prime 2482553 := by
  refine primeOfLucasCertificate 2482553 3 [(2, 3), (37, 1), (8387, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_8387, by reduce_mod_char; decide⟩

private theorem prime_2483077 : Nat.Prime 2483077 := by
  refine primeOfLucasCertificate 2483077 5 [(2, 2), (3, 1), (206923, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_206923, by reduce_mod_char; decide⟩

private theorem prime_2483603 : Nat.Prime 2483603 := by
  refine primeOfLucasCertificate 2483603 2 [(2, 1), (11, 1), (79, 1), (1429, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_1429, by reduce_mod_char; decide⟩

private theorem prime_2484127 : Nat.Prime 2484127 := by
  refine primeOfLucasCertificate 2484127 6 [(2, 1), (3, 2), (138007, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_138007, by reduce_mod_char; decide⟩

private theorem prime_2484653 : Nat.Prime 2484653 := by
  refine primeOfLucasCertificate 2484653 2 [(2, 2), (17, 1), (61, 1), (599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_599, by reduce_mod_char; decide⟩

private theorem prime_2485169 : Nat.Prime 2485169 := by
  refine primeOfLucasCertificate 2485169 3 [(2, 4), (7, 1), (22189, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_22189, by reduce_mod_char; decide⟩

private theorem prime_2485687 : Nat.Prime 2485687 := by
  refine primeOfLucasCertificate 2485687 3 [(2, 1), (3, 1), (7, 1), (59183, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_59183, by reduce_mod_char; decide⟩

private theorem prime_2486203 : Nat.Prime 2486203 := by
  refine primeOfLucasCertificate 2486203 2 [(2, 1), (3, 1), (414367, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_414367, by reduce_mod_char; decide⟩

private theorem prime_2486717 : Nat.Prime 2486717 := by
  refine primeOfLucasCertificate 2486717 2 [(2, 2), (621679, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_621679, by reduce_mod_char; decide⟩

private theorem prime_2487229 : Nat.Prime 2487229 := by
  refine primeOfLucasCertificate 2487229 2 [(2, 2), (3, 1), (207269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_207269, by reduce_mod_char; decide⟩

private theorem prime_2487743 : Nat.Prime 2487743 := by
  refine primeOfLucasCertificate 2487743 5 [(2, 1), (179, 1), (6949, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩
  · exact ⟨prime_6949, by reduce_mod_char; decide⟩

private theorem prime_2488267 : Nat.Prime 2488267 := by
  refine primeOfLucasCertificate 2488267 11 [(2, 1), (3, 3), (11, 1), (59, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_2488781 : Nat.Prime 2488781 := by
  refine primeOfLucasCertificate 2488781 2 [(2, 2), (5, 1), (7, 1), (29, 1), (613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_613, by reduce_mod_char; decide⟩

private theorem prime_2489287 : Nat.Prime 2489287 := by
  refine primeOfLucasCertificate 2489287 3 [(2, 1), (3, 1), (37, 1), (11213, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_11213, by reduce_mod_char; decide⟩

private theorem prime_2489813 : Nat.Prime 2489813 := by
  refine primeOfLucasCertificate 2489813 2 [(2, 2), (13, 1), (47881, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_47881, by reduce_mod_char; decide⟩

private theorem prime_2490337 : Nat.Prime 2490337 := by
  refine primeOfLucasCertificate 2490337 7 [(2, 5), (3, 2), (8647, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_8647, by reduce_mod_char; decide⟩

private theorem prime_2490847 : Nat.Prime 2490847 := by
  refine primeOfLucasCertificate 2490847 3 [(2, 1), (3, 1), (415141, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_415141, by reduce_mod_char; decide⟩

private theorem prime_2491369 : Nat.Prime 2491369 := by
  refine primeOfLucasCertificate 2491369 7 [(2, 3), (3, 1), (11, 1), (9437, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_9437, by reduce_mod_char; decide⟩

private theorem prime_2491891 : Nat.Prime 2491891 := by
  refine primeOfLucasCertificate 2491891 2 [(2, 1), (3, 1), (5, 1), (83063, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_83063, by reduce_mod_char; decide⟩

private theorem prime_2492417 : Nat.Prime 2492417 := by
  refine primeOfLucasCertificate 2492417 3 [(2, 11), (1217, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1217, by reduce_mod_char; decide⟩

private theorem prime_2492899 : Nat.Prime 2492899 := by
  refine primeOfLucasCertificate 2492899 2 [(2, 1), (3, 1), (29, 1), (14327, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_14327, by reduce_mod_char; decide⟩

private theorem prime_2493419 : Nat.Prime 2493419 := by
  refine primeOfLucasCertificate 2493419 2 [(2, 1), (401, 1), (3109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_401, by reduce_mod_char; decide⟩
  · exact ⟨prime_3109, by reduce_mod_char; decide⟩

private theorem prime_2493943 : Nat.Prime 2493943 := by
  refine primeOfLucasCertificate 2493943 3 [(2, 1), (3, 1), (11, 1), (29, 1), (1303, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_1303, by reduce_mod_char; decide⟩

private theorem prime_2494469 : Nat.Prime 2494469 := by
  refine primeOfLucasCertificate 2494469 2 [(2, 2), (623617, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_623617, by reduce_mod_char; decide⟩

private theorem prime_2494993 : Nat.Prime 2494993 := by
  refine primeOfLucasCertificate 2494993 10 [(2, 4), (3, 1), (59, 1), (881, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_881, by reduce_mod_char; decide⟩

private theorem prime_2495509 : Nat.Prime 2495509 := by
  refine primeOfLucasCertificate 2495509 2 [(2, 2), (3, 1), (29, 1), (71, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_2496031 : Nat.Prime 2496031 := by
  refine primeOfLucasCertificate 2496031 6 [(2, 1), (3, 1), (5, 1), (19, 1), (29, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_2496553 : Nat.Prime 2496553 := by
  refine primeOfLucasCertificate 2496553 7 [(2, 3), (3, 1), (17, 1), (29, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_2497067 : Nat.Prime 2497067 := by
  refine primeOfLucasCertificate 2497067 2 [(2, 1), (11, 1), (13, 1), (8731, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_8731, by reduce_mod_char; decide⟩

private theorem prime_2497591 : Nat.Prime 2497591 := by
  refine primeOfLucasCertificate 2497591 13 [(2, 1), (3, 2), (5, 1), (27751, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_27751, by reduce_mod_char; decide⟩

private theorem prime_2498107 : Nat.Prime 2498107 := by
  refine primeOfLucasCertificate 2498107 2 [(2, 1), (3, 1), (13, 1), (32027, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_32027, by reduce_mod_char; decide⟩

private theorem prime_2498603 : Nat.Prime 2498603 := by
  refine primeOfLucasCertificate 2498603 2 [(2, 1), (1249301, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1249301, by reduce_mod_char; decide⟩

private theorem prime_2499121 : Nat.Prime 2499121 := by
  refine primeOfLucasCertificate 2499121 23 [(2, 4), (3, 3), (5, 1), (13, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_2499643 : Nat.Prime 2499643 := by
  refine primeOfLucasCertificate 2499643 3 [(2, 1), (3, 2), (138869, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_138869, by reduce_mod_char; decide⟩

private theorem prime_2500171 : Nat.Prime 2500171 := by
  refine primeOfLucasCertificate 2500171 2 [(2, 1), (3, 1), (5, 1), (83339, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_83339, by reduce_mod_char; decide⟩

private theorem prime_2500679 : Nat.Prime 2500679 := by
  refine primeOfLucasCertificate 2500679 11 [(2, 1), (109, 1), (11471, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩
  · exact ⟨prime_11471, by reduce_mod_char; decide⟩

private theorem prime_2501201 : Nat.Prime 2501201 := by
  refine primeOfLucasCertificate 2501201 6 [(2, 4), (5, 2), (13, 2), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_2501699 : Nat.Prime 2501699 := by
  refine primeOfLucasCertificate 2501699 2 [(2, 1), (331, 1), (3779, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_331, by reduce_mod_char; decide⟩
  · exact ⟨prime_3779, by reduce_mod_char; decide⟩

private theorem prime_2502211 : Nat.Prime 2502211 := by
  refine primeOfLucasCertificate 2502211 14 [(2, 1), (3, 1), (5, 1), (83407, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_83407, by reduce_mod_char; decide⟩

private theorem prime_2502733 : Nat.Prime 2502733 := by
  refine primeOfLucasCertificate 2502733 2 [(2, 2), (3, 1), (73, 1), (2857, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_2857, by reduce_mod_char; decide⟩

private theorem prime_2503261 : Nat.Prime 2503261 := by
  refine primeOfLucasCertificate 2503261 2 [(2, 2), (3, 2), (5, 1), (13907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13907, by reduce_mod_char; decide⟩

private theorem prime_2503759 : Nat.Prime 2503759 := by
  refine primeOfLucasCertificate 2503759 3 [(2, 1), (3, 1), (417293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_417293, by reduce_mod_char; decide⟩

private theorem prime_2504269 : Nat.Prime 2504269 := by
  refine primeOfLucasCertificate 2504269 6 [(2, 2), (3, 2), (13, 1), (5351, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_5351, by reduce_mod_char; decide⟩

private theorem prime_2504791 : Nat.Prime 2504791 := by
  refine primeOfLucasCertificate 2504791 6 [(2, 1), (3, 3), (5, 1), (9277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_9277, by reduce_mod_char; decide⟩

private theorem prime_2505311 : Nat.Prime 2505311 := by
  refine primeOfLucasCertificate 2505311 7 [(2, 1), (5, 1), (29, 1), (53, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_2505829 : Nat.Prime 2505829 := by
  refine primeOfLucasCertificate 2505829 2 [(2, 2), (3, 1), (13, 1), (16063, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_16063, by reduce_mod_char; decide⟩

private theorem prime_2506337 : Nat.Prime 2506337 := by
  refine primeOfLucasCertificate 2506337 3 [(2, 5), (7, 1), (67, 1), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_2506859 : Nat.Prime 2506859 := by
  refine primeOfLucasCertificate 2506859 2 [(2, 1), (823, 1), (1523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_823, by reduce_mod_char; decide⟩
  · exact ⟨prime_1523, by reduce_mod_char; decide⟩

private theorem prime_2507387 : Nat.Prime 2507387 := by
  refine primeOfLucasCertificate 2507387 5 [(2, 1), (7, 1), (179099, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_179099, by reduce_mod_char; decide⟩

private theorem prime_2507909 : Nat.Prime 2507909 := by
  refine primeOfLucasCertificate 2507909 3 [(2, 2), (13, 1), (17, 1), (2837, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_2837, by reduce_mod_char; decide⟩

private theorem prime_2508433 : Nat.Prime 2508433 := by
  refine primeOfLucasCertificate 2508433 5 [(2, 4), (3, 1), (52259, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_52259, by reduce_mod_char; decide⟩

private theorem prime_2508953 : Nat.Prime 2508953 := by
  refine primeOfLucasCertificate 2508953 3 [(2, 3), (313619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_313619, by reduce_mod_char; decide⟩

private theorem prime_2509433 : Nat.Prime 2509433 := by
  refine primeOfLucasCertificate 2509433 3 [(2, 3), (313679, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_313679, by reduce_mod_char; decide⟩

private theorem prime_2509961 : Nat.Prime 2509961 := by
  refine primeOfLucasCertificate 2509961 3 [(2, 3), (5, 1), (131, 1), (479, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩
  · exact ⟨prime_479, by reduce_mod_char; decide⟩

private theorem prime_2510477 : Nat.Prime 2510477 := by
  refine primeOfLucasCertificate 2510477 2 [(2, 2), (627619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_627619, by reduce_mod_char; decide⟩

private theorem prime_2511001 : Nat.Prime 2511001 := by
  refine primeOfLucasCertificate 2511001 7 [(2, 3), (3, 4), (5, 3), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_2511521 : Nat.Prime 2511521 := by
  refine primeOfLucasCertificate 2511521 7 [(2, 5), (5, 1), (11, 1), (1427, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1427, by reduce_mod_char; decide⟩

private theorem prime_2512033 : Nat.Prime 2512033 := by
  refine primeOfLucasCertificate 2512033 5 [(2, 5), (3, 1), (137, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_2512561 : Nat.Prime 2512561 := by
  refine primeOfLucasCertificate 2512561 11 [(2, 4), (3, 1), (5, 1), (19, 2), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_2513089 : Nat.Prime 2513089 := by
  refine primeOfLucasCertificate 2513089 7 [(2, 6), (3, 2), (4363, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_4363, by reduce_mod_char; decide⟩

private theorem prime_2513617 : Nat.Prime 2513617 := by
  refine primeOfLucasCertificate 2513617 5 [(2, 4), (3, 1), (7, 1), (7481, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_7481, by reduce_mod_char; decide⟩

private theorem prime_2514139 : Nat.Prime 2514139 := by
  refine primeOfLucasCertificate 2514139 10 [(2, 1), (3, 1), (11, 2), (3463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_3463, by reduce_mod_char; decide⟩

private theorem prime_2514661 : Nat.Prime 2514661 := by
  refine primeOfLucasCertificate 2514661 13 [(2, 2), (3, 1), (5, 1), (41911, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41911, by reduce_mod_char; decide⟩

private theorem prime_2515189 : Nat.Prime 2515189 := by
  refine primeOfLucasCertificate 2515189 2 [(2, 2), (3, 1), (13, 1), (23, 1), (701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_701, by reduce_mod_char; decide⟩

private theorem prime_2515703 : Nat.Prime 2515703 := by
  refine primeOfLucasCertificate 2515703 5 [(2, 1), (7, 1), (179693, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_179693, by reduce_mod_char; decide⟩

private theorem prime_2516209 : Nat.Prime 2516209 := by
  refine primeOfLucasCertificate 2516209 7 [(2, 4), (3, 1), (19, 1), (31, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_2516713 : Nat.Prime 2516713 := by
  refine primeOfLucasCertificate 2516713 5 [(2, 3), (3, 1), (11, 1), (9533, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_9533, by reduce_mod_char; decide⟩

private theorem prime_2517239 : Nat.Prime 2517239 := by
  refine primeOfLucasCertificate 2517239 7 [(2, 1), (137, 1), (9187, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩
  · exact ⟨prime_9187, by reduce_mod_char; decide⟩

private theorem prime_2517761 : Nat.Prime 2517761 := by
  refine primeOfLucasCertificate 2517761 3 [(2, 8), (5, 1), (7, 1), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_2518289 : Nat.Prime 2518289 := by
  refine primeOfLucasCertificate 2518289 3 [(2, 4), (157393, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_157393, by reduce_mod_char; decide⟩

private theorem prime_2518793 : Nat.Prime 2518793 := by
  refine primeOfLucasCertificate 2518793 3 [(2, 3), (19, 1), (73, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_2519273 : Nat.Prime 2519273 := by
  refine primeOfLucasCertificate 2519273 3 [(2, 3), (7, 1), (44987, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_44987, by reduce_mod_char; decide⟩

private theorem prime_2519801 : Nat.Prime 2519801 := by
  refine primeOfLucasCertificate 2519801 6 [(2, 3), (5, 2), (43, 1), (293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩

private theorem prime_2520319 : Nat.Prime 2520319 := by
  refine primeOfLucasCertificate 2520319 7 [(2, 1), (3, 1), (17, 1), (24709, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_24709, by reduce_mod_char; decide⟩

private theorem prime_2520841 : Nat.Prime 2520841 := by
  refine primeOfLucasCertificate 2520841 37 [(2, 3), (3, 1), (5, 1), (7, 1), (3001, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3001, by reduce_mod_char; decide⟩

private theorem prime_2521367 : Nat.Prime 2521367 := by
  refine primeOfLucasCertificate 2521367 5 [(2, 1), (167, 1), (7549, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩
  · exact ⟨prime_7549, by reduce_mod_char; decide⟩

private theorem prime_2521847 : Nat.Prime 2521847 := by
  refine primeOfLucasCertificate 2521847 5 [(2, 1), (37, 1), (53, 1), (643, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_643, by reduce_mod_char; decide⟩

private theorem prime_2522371 : Nat.Prime 2522371 := by
  refine primeOfLucasCertificate 2522371 2 [(2, 1), (3, 1), (5, 1), (83, 1), (1013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_1013, by reduce_mod_char; decide⟩

private theorem prime_2522881 : Nat.Prime 2522881 := by
  refine primeOfLucasCertificate 2522881 29 [(2, 8), (3, 3), (5, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_2523401 : Nat.Prime 2523401 := by
  refine primeOfLucasCertificate 2523401 3 [(2, 3), (5, 2), (11, 1), (31, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_2523931 : Nat.Prime 2523931 := by
  refine primeOfLucasCertificate 2523931 7 [(2, 1), (3, 1), (5, 1), (84131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_84131, by reduce_mod_char; decide⟩

private theorem prime_2524453 : Nat.Prime 2524453 := by
  refine primeOfLucasCertificate 2524453 5 [(2, 2), (3, 1), (7, 1), (41, 1), (733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_733, by reduce_mod_char; decide⟩

private theorem prime_2524979 : Nat.Prime 2524979 := by
  refine primeOfLucasCertificate 2524979 2 [(2, 1), (1069, 1), (1181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1069, by reduce_mod_char; decide⟩
  · exact ⟨prime_1181, by reduce_mod_char; decide⟩

private theorem prime_2525507 : Nat.Prime 2525507 := by
  refine primeOfLucasCertificate 2525507 2 [(2, 1), (1262753, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1262753, by reduce_mod_char; decide⟩

private theorem prime_2526037 : Nat.Prime 2526037 := by
  refine primeOfLucasCertificate 2526037 2 [(2, 2), (3, 1), (181, 1), (1163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩
  · exact ⟨prime_1163, by reduce_mod_char; decide⟩

private theorem prime_2526553 : Nat.Prime 2526553 := by
  refine primeOfLucasCertificate 2526553 5 [(2, 3), (3, 4), (7, 1), (557, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_557, by reduce_mod_char; decide⟩

private theorem prime_2527069 : Nat.Prime 2527069 := by
  refine primeOfLucasCertificate 2527069 2 [(2, 2), (3, 1), (251, 1), (839, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩
  · exact ⟨prime_839, by reduce_mod_char; decide⟩

private theorem prime_2527597 : Nat.Prime 2527597 := by
  refine primeOfLucasCertificate 2527597 2 [(2, 2), (3, 2), (61, 1), (1151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_1151, by reduce_mod_char; decide⟩

private theorem prime_2528077 : Nat.Prime 2528077 := by
  refine primeOfLucasCertificate 2528077 2 [(2, 2), (3, 1), (191, 1), (1103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩
  · exact ⟨prime_1103, by reduce_mod_char; decide⟩

private theorem prime_2528599 : Nat.Prime 2528599 := by
  refine primeOfLucasCertificate 2528599 13 [(2, 1), (3, 1), (421433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_421433, by reduce_mod_char; decide⟩

private theorem prime_2529101 : Nat.Prime 2529101 := by
  refine primeOfLucasCertificate 2529101 10 [(2, 2), (5, 2), (7, 1), (3613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3613, by reduce_mod_char; decide⟩

private theorem prime_2529619 : Nat.Prime 2529619 := by
  refine primeOfLucasCertificate 2529619 2 [(2, 1), (3, 1), (7, 1), (13, 1), (41, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_2530141 : Nat.Prime 2530141 := by
  refine primeOfLucasCertificate 2530141 2 [(2, 2), (3, 1), (5, 1), (42169, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_42169, by reduce_mod_char; decide⟩

private theorem prime_2530669 : Nat.Prime 2530669 := by
  refine primeOfLucasCertificate 2530669 2 [(2, 2), (3, 1), (7, 1), (47, 1), (641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_641, by reduce_mod_char; decide⟩

private theorem prime_2531197 : Nat.Prime 2531197 := by
  refine primeOfLucasCertificate 2531197 13 [(2, 2), (3, 3), (23, 1), (1019, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_1019, by reduce_mod_char; decide⟩

private theorem prime_2531717 : Nat.Prime 2531717 := by
  refine primeOfLucasCertificate 2531717 3 [(2, 2), (11, 1), (163, 1), (353, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩
  · exact ⟨prime_353, by reduce_mod_char; decide⟩

private theorem prime_2532241 : Nat.Prime 2532241 := by
  refine primeOfLucasCertificate 2532241 11 [(2, 4), (3, 2), (5, 1), (3517, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3517, by reduce_mod_char; decide⟩

private theorem prime_2532769 : Nat.Prime 2532769 := by
  refine primeOfLucasCertificate 2532769 11 [(2, 5), (3, 1), (7, 1), (3769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3769, by reduce_mod_char; decide⟩

private theorem prime_2533291 : Nat.Prime 2533291 := by
  refine primeOfLucasCertificate 2533291 2 [(2, 1), (3, 1), (5, 1), (84443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_84443, by reduce_mod_char; decide⟩

private theorem prime_2533813 : Nat.Prime 2533813 := by
  refine primeOfLucasCertificate 2533813 5 [(2, 2), (3, 1), (211151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_211151, by reduce_mod_char; decide⟩

private theorem prime_2534327 : Nat.Prime 2534327 := by
  refine primeOfLucasCertificate 2534327 5 [(2, 1), (17, 1), (131, 1), (569, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩
  · exact ⟨prime_569, by reduce_mod_char; decide⟩

private theorem prime_2534843 : Nat.Prime 2534843 := by
  refine primeOfLucasCertificate 2534843 2 [(2, 1), (71, 1), (17851, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_17851, by reduce_mod_char; decide⟩

private theorem prime_2535373 : Nat.Prime 2535373 := by
  refine primeOfLucasCertificate 2535373 5 [(2, 2), (3, 2), (7, 1), (10061, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_10061, by reduce_mod_char; decide⟩

private theorem prime_2535901 : Nat.Prime 2535901 := by
  refine primeOfLucasCertificate 2535901 2 [(2, 2), (3, 1), (5, 2), (79, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_2536423 : Nat.Prime 2536423 := by
  refine primeOfLucasCertificate 2536423 5 [(2, 1), (3, 1), (7, 1), (131, 1), (461, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩
  · exact ⟨prime_461, by reduce_mod_char; decide⟩

private theorem prime_2536943 : Nat.Prime 2536943 := by
  refine primeOfLucasCertificate 2536943 5 [(2, 1), (37, 1), (34283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_34283, by reduce_mod_char; decide⟩

private theorem prime_2537467 : Nat.Prime 2537467 := by
  refine primeOfLucasCertificate 2537467 7 [(2, 1), (3, 1), (422911, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_422911, by reduce_mod_char; decide⟩

private theorem prime_2537987 : Nat.Prime 2537987 := by
  refine primeOfLucasCertificate 2537987 2 [(2, 1), (11, 1), (115363, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_115363, by reduce_mod_char; decide⟩

private theorem prime_2538511 : Nat.Prime 2538511 := by
  refine primeOfLucasCertificate 2538511 3 [(2, 1), (3, 1), (5, 1), (13, 1), (23, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_2538983 : Nat.Prime 2538983 := by
  refine primeOfLucasCertificate 2538983 5 [(2, 1), (277, 1), (4583, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩
  · exact ⟨prime_4583, by reduce_mod_char; decide⟩

private theorem prime_2539513 : Nat.Prime 2539513 := by
  refine primeOfLucasCertificate 2539513 5 [(2, 3), (3, 4), (3919, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_3919, by reduce_mod_char; decide⟩

private theorem prime_2540033 : Nat.Prime 2540033 := by
  refine primeOfLucasCertificate 2540033 3 [(2, 9), (11, 2), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_2540563 : Nat.Prime 2540563 := by
  refine primeOfLucasCertificate 2540563 3 [(2, 1), (3, 1), (423427, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_423427, by reduce_mod_char; decide⟩

private theorem prime_2541089 : Nat.Prime 2541089 := by
  refine primeOfLucasCertificate 2541089 3 [(2, 5), (11, 1), (7219, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_7219, by reduce_mod_char; decide⟩

private theorem prime_2541613 : Nat.Prime 2541613 := by
  refine primeOfLucasCertificate 2541613 2 [(2, 2), (3, 1), (211801, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_211801, by reduce_mod_char; decide⟩

private theorem prime_2542139 : Nat.Prime 2542139 := by
  refine primeOfLucasCertificate 2542139 2 [(2, 1), (1271069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1271069, by reduce_mod_char; decide⟩

private theorem prime_2542669 : Nat.Prime 2542669 := by
  refine primeOfLucasCertificate 2542669 2 [(2, 2), (3, 1), (211889, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_211889, by reduce_mod_char; decide⟩

private theorem prime_2543201 : Nat.Prime 2543201 := by
  refine primeOfLucasCertificate 2543201 7 [(2, 5), (5, 2), (11, 1), (17, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_2543729 : Nat.Prime 2543729 := by
  refine primeOfLucasCertificate 2543729 3 [(2, 4), (11, 1), (97, 1), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_2544253 : Nat.Prime 2544253 := by
  refine primeOfLucasCertificate 2544253 5 [(2, 2), (3, 1), (19, 1), (11159, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_11159, by reduce_mod_char; decide⟩

private theorem prime_2544769 : Nat.Prime 2544769 := by
  refine primeOfLucasCertificate 2544769 7 [(2, 7), (3, 2), (47, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2545271 : Nat.Prime 2545271 := by
  refine primeOfLucasCertificate 2545271 11 [(2, 1), (5, 1), (7, 1), (13, 1), (2797, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_2797, by reduce_mod_char; decide⟩

private theorem prime_2545783 : Nat.Prime 2545783 := by
  refine primeOfLucasCertificate 2545783 3 [(2, 1), (3, 1), (31, 1), (13687, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_13687, by reduce_mod_char; decide⟩

private theorem prime_2546293 : Nat.Prime 2546293 := by
  refine primeOfLucasCertificate 2546293 15 [(2, 2), (3, 1), (7, 1), (30313, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_30313, by reduce_mod_char; decide⟩

private theorem prime_2546777 : Nat.Prime 2546777 := by
  refine primeOfLucasCertificate 2546777 3 [(2, 3), (318347, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_318347, by reduce_mod_char; decide⟩

private theorem prime_2547271 : Nat.Prime 2547271 := by
  refine primeOfLucasCertificate 2547271 3 [(2, 1), (3, 2), (5, 1), (11, 1), (31, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_2547791 : Nat.Prime 2547791 := by
  refine primeOfLucasCertificate 2547791 11 [(2, 1), (5, 1), (7, 1), (17, 1), (2141, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_2141, by reduce_mod_char; decide⟩

private theorem prime_2548319 : Nat.Prime 2548319 := by
  refine primeOfLucasCertificate 2548319 7 [(2, 1), (19, 1), (67061, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_67061, by reduce_mod_char; decide⟩

private theorem prime_2548849 : Nat.Prime 2548849 := by
  refine primeOfLucasCertificate 2548849 17 [(2, 4), (3, 1), (53101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53101, by reduce_mod_char; decide⟩

private theorem prime_2549381 : Nat.Prime 2549381 := by
  refine primeOfLucasCertificate 2549381 2 [(2, 2), (5, 1), (41, 1), (3109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_3109, by reduce_mod_char; decide⟩

private theorem prime_2549903 : Nat.Prime 2549903 := by
  refine primeOfLucasCertificate 2549903 5 [(2, 1), (983, 1), (1297, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_983, by reduce_mod_char; decide⟩
  · exact ⟨prime_1297, by reduce_mod_char; decide⟩

private theorem prime_2550407 : Nat.Prime 2550407 := by
  refine primeOfLucasCertificate 2550407 5 [(2, 1), (1275203, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1275203, by reduce_mod_char; decide⟩

private theorem prime_2550937 : Nat.Prime 2550937 := by
  refine primeOfLucasCertificate 2550937 15 [(2, 3), (3, 1), (157, 1), (677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩
  · exact ⟨prime_677, by reduce_mod_char; decide⟩

private theorem prime_2551469 : Nat.Prime 2551469 := by
  refine primeOfLucasCertificate 2551469 2 [(2, 2), (439, 1), (1453, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩
  · exact ⟨prime_1453, by reduce_mod_char; decide⟩

private theorem prime_2551999 : Nat.Prime 2551999 := by
  refine primeOfLucasCertificate 2551999 3 [(2, 1), (3, 1), (425333, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_425333, by reduce_mod_char; decide⟩

private theorem prime_2552531 : Nat.Prime 2552531 := by
  refine primeOfLucasCertificate 2552531 2 [(2, 1), (5, 1), (255253, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_255253, by reduce_mod_char; decide⟩

private theorem prime_2553053 : Nat.Prime 2553053 := by
  refine primeOfLucasCertificate 2553053 2 [(2, 2), (638263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_638263, by reduce_mod_char; decide⟩

private theorem prime_2553559 : Nat.Prime 2553559 := by
  refine primeOfLucasCertificate 2553559 3 [(2, 1), (3, 1), (7, 1), (163, 1), (373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩
  · exact ⟨prime_373, by reduce_mod_char; decide⟩

private theorem prime_2554087 : Nat.Prime 2554087 := by
  refine primeOfLucasCertificate 2554087 5 [(2, 1), (3, 1), (425681, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_425681, by reduce_mod_char; decide⟩

private theorem prime_2554589 : Nat.Prime 2554589 := by
  refine primeOfLucasCertificate 2554589 2 [(2, 2), (19, 1), (33613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_33613, by reduce_mod_char; decide⟩

private theorem prime_2555099 : Nat.Prime 2555099 := by
  refine primeOfLucasCertificate 2555099 2 [(2, 1), (7, 1), (13, 1), (101, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_2555629 : Nat.Prime 2555629 := by
  refine primeOfLucasCertificate 2555629 2 [(2, 2), (3, 1), (212969, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_212969, by reduce_mod_char; decide⟩

private theorem prime_2556161 : Nat.Prime 2556161 := by
  refine primeOfLucasCertificate 2556161 6 [(2, 8), (5, 1), (1997, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1997, by reduce_mod_char; decide⟩

private theorem prime_2556689 : Nat.Prime 2556689 := by
  refine primeOfLucasCertificate 2556689 3 [(2, 4), (159793, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_159793, by reduce_mod_char; decide⟩

private theorem prime_2557213 : Nat.Prime 2557213 := by
  refine primeOfLucasCertificate 2557213 5 [(2, 2), (3, 1), (7, 2), (4349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_4349, by reduce_mod_char; decide⟩

private theorem prime_2557741 : Nat.Prime 2557741 := by
  refine primeOfLucasCertificate 2557741 2 [(2, 2), (3, 1), (5, 1), (47, 1), (907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_907, by reduce_mod_char; decide⟩

private theorem prime_2558251 : Nat.Prime 2558251 := by
  refine primeOfLucasCertificate 2558251 2 [(2, 1), (3, 3), (5, 3), (379, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_379, by reduce_mod_char; decide⟩

private theorem prime_2558783 : Nat.Prime 2558783 := by
  refine primeOfLucasCertificate 2558783 5 [(2, 1), (271, 1), (4721, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩
  · exact ⟨prime_4721, by reduce_mod_char; decide⟩

private theorem prime_2559313 : Nat.Prime 2559313 := by
  refine primeOfLucasCertificate 2559313 5 [(2, 4), (3, 2), (7, 1), (2539, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2539, by reduce_mod_char; decide⟩

private theorem prime_2559839 : Nat.Prime 2559839 := by
  refine primeOfLucasCertificate 2559839 7 [(2, 1), (1279919, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1279919, by reduce_mod_char; decide⟩

private theorem prime_2560373 : Nat.Prime 2560373 := by
  refine primeOfLucasCertificate 2560373 2 [(2, 2), (47, 1), (13619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_13619, by reduce_mod_char; decide⟩

private theorem prime_2560891 : Nat.Prime 2560891 := by
  refine primeOfLucasCertificate 2560891 10 [(2, 1), (3, 1), (5, 1), (85363, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_85363, by reduce_mod_char; decide⟩

private theorem prime_2561423 : Nat.Prime 2561423 := by
  refine primeOfLucasCertificate 2561423 5 [(2, 1), (619, 1), (2069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_619, by reduce_mod_char; decide⟩
  · exact ⟨prime_2069, by reduce_mod_char; decide⟩

private theorem prime_2561953 : Nat.Prime 2561953 := by
  refine primeOfLucasCertificate 2561953 15 [(2, 5), (3, 1), (26687, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_26687, by reduce_mod_char; decide⟩

private theorem prime_2562467 : Nat.Prime 2562467 := by
  refine primeOfLucasCertificate 2562467 2 [(2, 1), (883, 1), (1451, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_883, by reduce_mod_char; decide⟩
  · exact ⟨prime_1451, by reduce_mod_char; decide⟩

private theorem prime_2562983 : Nat.Prime 2562983 := by
  refine primeOfLucasCertificate 2562983 5 [(2, 1), (23, 1), (55717, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_55717, by reduce_mod_char; decide⟩

private theorem prime_2563507 : Nat.Prime 2563507 := by
  refine primeOfLucasCertificate 2563507 5 [(2, 1), (3, 2), (11, 3), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_2564039 : Nat.Prime 2564039 := by
  refine primeOfLucasCertificate 2564039 7 [(2, 1), (47, 1), (27277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_27277, by reduce_mod_char; decide⟩

private theorem prime_2564567 : Nat.Prime 2564567 := by
  refine primeOfLucasCertificate 2564567 5 [(2, 1), (479, 1), (2677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_479, by reduce_mod_char; decide⟩
  · exact ⟨prime_2677, by reduce_mod_char; decide⟩

private theorem prime_2565089 : Nat.Prime 2565089 := by
  refine primeOfLucasCertificate 2565089 6 [(2, 5), (71, 1), (1129, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_1129, by reduce_mod_char; decide⟩

private theorem prime_2565611 : Nat.Prime 2565611 := by
  refine primeOfLucasCertificate 2565611 2 [(2, 1), (5, 1), (256561, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_256561, by reduce_mod_char; decide⟩

private theorem prime_2566141 : Nat.Prime 2566141 := by
  refine primeOfLucasCertificate 2566141 2 [(2, 2), (3, 1), (5, 1), (19, 1), (2251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_2251, by reduce_mod_char; decide⟩

private theorem prime_2566673 : Nat.Prime 2566673 := by
  refine primeOfLucasCertificate 2566673 3 [(2, 4), (19, 1), (8443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_8443, by reduce_mod_char; decide⟩

private theorem prime_2567197 : Nat.Prime 2567197 := by
  refine primeOfLucasCertificate 2567197 2 [(2, 2), (3, 2), (29, 1), (2459, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_2459, by reduce_mod_char; decide⟩

private theorem prime_2567729 : Nat.Prime 2567729 := by
  refine primeOfLucasCertificate 2567729 3 [(2, 4), (160483, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_160483, by reduce_mod_char; decide⟩

private theorem prime_2568263 : Nat.Prime 2568263 := by
  refine primeOfLucasCertificate 2568263 5 [(2, 1), (1284131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1284131, by reduce_mod_char; decide⟩

private theorem prime_2568793 : Nat.Prime 2568793 := by
  refine primeOfLucasCertificate 2568793 7 [(2, 3), (3, 1), (107033, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_107033, by reduce_mod_char; decide⟩

private theorem prime_2569327 : Nat.Prime 2569327 := by
  refine primeOfLucasCertificate 2569327 3 [(2, 1), (3, 1), (428221, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_428221, by reduce_mod_char; decide⟩

private theorem prime_2569841 : Nat.Prime 2569841 := by
  refine primeOfLucasCertificate 2569841 3 [(2, 4), (5, 1), (7, 1), (13, 1), (353, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_353, by reduce_mod_char; decide⟩

private theorem prime_2570371 : Nat.Prime 2570371 := by
  refine primeOfLucasCertificate 2570371 2 [(2, 1), (3, 1), (5, 1), (11, 1), (7789, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_7789, by reduce_mod_char; decide⟩

private theorem prime_2570903 : Nat.Prime 2570903 := by
  refine primeOfLucasCertificate 2570903 5 [(2, 1), (1285451, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1285451, by reduce_mod_char; decide⟩

private theorem prime_2571427 : Nat.Prime 2571427 := by
  refine primeOfLucasCertificate 2571427 3 [(2, 1), (3, 5), (11, 1), (13, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_2571953 : Nat.Prime 2571953 := by
  refine primeOfLucasCertificate 2571953 3 [(2, 4), (23, 1), (29, 1), (241, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩

private theorem prime_2572487 : Nat.Prime 2572487 := by
  refine primeOfLucasCertificate 2572487 5 [(2, 1), (7, 1), (19, 2), (509, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_509, by reduce_mod_char; decide⟩

private theorem prime_2573003 : Nat.Prime 2573003 := by
  refine primeOfLucasCertificate 2573003 2 [(2, 1), (937, 1), (1373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_937, by reduce_mod_char; decide⟩
  · exact ⟨prime_1373, by reduce_mod_char; decide⟩

private theorem prime_2573533 : Nat.Prime 2573533 := by
  refine primeOfLucasCertificate 2573533 2 [(2, 2), (3, 4), (13, 2), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2574059 : Nat.Prime 2574059 := by
  refine primeOfLucasCertificate 2574059 2 [(2, 1), (89, 1), (14461, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_14461, by reduce_mod_char; decide⟩

private theorem prime_2574589 : Nat.Prime 2574589 := by
  refine primeOfLucasCertificate 2574589 2 [(2, 2), (3, 1), (103, 1), (2083, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_2083, by reduce_mod_char; decide⟩

private theorem prime_2575123 : Nat.Prime 2575123 := by
  refine primeOfLucasCertificate 2575123 2 [(2, 1), (3, 1), (11, 2), (3547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_3547, by reduce_mod_char; decide⟩

private theorem prime_2575633 : Nat.Prime 2575633 := by
  refine primeOfLucasCertificate 2575633 5 [(2, 4), (3, 1), (23, 1), (2333, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_2333, by reduce_mod_char; decide⟩

private theorem prime_2576159 : Nat.Prime 2576159 := by
  refine primeOfLucasCertificate 2576159 11 [(2, 1), (13, 1), (99083, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_99083, by reduce_mod_char; decide⟩

private theorem prime_2576683 : Nat.Prime 2576683 := by
  refine primeOfLucasCertificate 2576683 2 [(2, 1), (3, 2), (257, 1), (557, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩
  · exact ⟨prime_557, by reduce_mod_char; decide⟩

private theorem prime_2577203 : Nat.Prime 2577203 := by
  refine primeOfLucasCertificate 2577203 2 [(2, 1), (107, 1), (12043, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_12043, by reduce_mod_char; decide⟩

private theorem prime_2577739 : Nat.Prime 2577739 := by
  refine primeOfLucasCertificate 2577739 10 [(2, 1), (3, 1), (61, 1), (7043, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_7043, by reduce_mod_char; decide⟩

private theorem prime_2578273 : Nat.Prime 2578273 := by
  refine primeOfLucasCertificate 2578273 7 [(2, 5), (3, 1), (107, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_2578801 : Nat.Prime 2578801 := by
  refine primeOfLucasCertificate 2578801 17 [(2, 4), (3, 1), (5, 2), (7, 1), (307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_307, by reduce_mod_char; decide⟩

private theorem prime_2579333 : Nat.Prime 2579333 := by
  refine primeOfLucasCertificate 2579333 2 [(2, 2), (7, 1), (92119, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_92119, by reduce_mod_char; decide⟩

private theorem prime_2579827 : Nat.Prime 2579827 := by
  refine primeOfLucasCertificate 2579827 3 [(2, 1), (3, 1), (429971, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_429971, by reduce_mod_char; decide⟩

private theorem prime_2580341 : Nat.Prime 2580341 := by
  refine primeOfLucasCertificate 2580341 2 [(2, 2), (5, 1), (7, 2), (2633, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2633, by reduce_mod_char; decide⟩

private theorem prime_2580859 : Nat.Prime 2580859 := by
  refine primeOfLucasCertificate 2580859 7 [(2, 1), (3, 2), (7, 1), (20483, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_20483, by reduce_mod_char; decide⟩

private theorem prime_2581393 : Nat.Prime 2581393 := by
  refine primeOfLucasCertificate 2581393 5 [(2, 4), (3, 1), (11, 1), (4889, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_4889, by reduce_mod_char; decide⟩

private theorem prime_2581927 : Nat.Prime 2581927 := by
  refine primeOfLucasCertificate 2581927 3 [(2, 1), (3, 1), (17, 2), (1489, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1489, by reduce_mod_char; decide⟩

private theorem prime_2582443 : Nat.Prime 2582443 := by
  refine primeOfLucasCertificate 2582443 2 [(2, 1), (3, 4), (19, 1), (839, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_839, by reduce_mod_char; decide⟩

private theorem prime_2582971 : Nat.Prime 2582971 := by
  refine primeOfLucasCertificate 2582971 2 [(2, 1), (3, 1), (5, 1), (13, 1), (37, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_2583499 : Nat.Prime 2583499 := by
  refine primeOfLucasCertificate 2583499 3 [(2, 1), (3, 1), (23, 1), (97, 1), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

theorem gapBatch072 : ∀ x : ℕ, 2435220 ≤ x → x ≤ 2459621 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 2435220 2459621 [
    (⟨2435203, prime_2435203⟩, 2435723), (⟨2435711, prime_2435711⟩, 2436231), (⟨2436211, prime_2436211⟩, 2436731),
    (⟨2436719, prime_2436719⟩, 2437239), (⟨2437223, prime_2437223⟩, 2437743), (⟨2437741, prime_2437741⟩, 2438261),
    (⟨2438239, prime_2438239⟩, 2438759), (⟨2438717, prime_2438717⟩, 2439237), (⟨2439221, prime_2439221⟩, 2439741),
    (⟨2439739, prime_2439739⟩, 2440259), (⟨2440259, prime_2440259⟩, 2440779), (⟨2440751, prime_2440751⟩, 2441271),
    (⟨2441269, prime_2441269⟩, 2441789), (⟨2441779, prime_2441779⟩, 2442299), (⟨2442289, prime_2442289⟩, 2442809),
    (⟨2442809, prime_2442809⟩, 2443329), (⟨2443283, prime_2443283⟩, 2443804), (⟨2443789, prime_2443789⟩, 2444310),
    (⟨2444291, prime_2444291⟩, 2444812), (⟨2444809, prime_2444809⟩, 2445330), (⟨2445301, prime_2445301⟩, 2445822),
    (⟨2445799, prime_2445799⟩, 2446320), (⟨2446319, prime_2446319⟩, 2446840), (⟨2446841, prime_2446841⟩, 2447362),
    (⟨2447359, prime_2447359⟩, 2447880), (⟨2447843, prime_2447843⟩, 2448364), (⟨2448361, prime_2448361⟩, 2448882),
    (⟨2448883, prime_2448883⟩, 2449404), (⟨2449399, prime_2449399⟩, 2449920), (⟨2449919, prime_2449919⟩, 2450440),
    (⟨2450417, prime_2450417⟩, 2450938), (⟨2450933, prime_2450933⟩, 2451454), (⟨2451443, prime_2451443⟩, 2451964),
    (⟨2451947, prime_2451947⟩, 2452468), (⟨2452459, prime_2452459⟩, 2452981), (⟨2452963, prime_2452963⟩, 2453485),
    (⟨2453483, prime_2453483⟩, 2454005), (⟨2453999, prime_2453999⟩, 2454521), (⟨2454503, prime_2454503⟩, 2455025),
    (⟨2455003, prime_2455003⟩, 2455525), (⟨2455513, prime_2455513⟩, 2456035), (⟨2456033, prime_2456033⟩, 2456555),
    (⟨2456539, prime_2456539⟩, 2457061), (⟨2457047, prime_2457047⟩, 2457569), (⟨2457569, prime_2457569⟩, 2458091),
    (⟨2458063, prime_2458063⟩, 2458585), (⟨2458583, prime_2458583⟩, 2459105), (⟨2459099, prime_2459099⟩, 2459621)] (by decide +kernel)

theorem gapBatch073 : ∀ x : ℕ, 2459622 ≤ x → x ≤ 2484128 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 2459622 2484128 [
    (⟨2459621, prime_2459621⟩, 2460143), (⟨2460137, prime_2460137⟩, 2460659), (⟨2460659, prime_2460659⟩, 2461181),
    (⟨2461171, prime_2461171⟩, 2461693), (⟨2461649, prime_2461649⟩, 2462171), (⟨2462171, prime_2462171⟩, 2462694),
    (⟨2462689, prime_2462689⟩, 2463212), (⟨2463211, prime_2463211⟩, 2463734), (⟨2463707, prime_2463707⟩, 2464230),
    (⟨2464213, prime_2464213⟩, 2464736), (⟨2464733, prime_2464733⟩, 2465256), (⟨2465251, prime_2465251⟩, 2465774),
    (⟨2465753, prime_2465753⟩, 2466276), (⟨2466271, prime_2466271⟩, 2466794), (⟨2466787, prime_2466787⟩, 2467310),
    (⟨2467307, prime_2467307⟩, 2467830), (⟨2467783, prime_2467783⟩, 2468306), (⟨2468303, prime_2468303⟩, 2468826),
    (⟨2468821, prime_2468821⟩, 2469344), (⟨2469331, prime_2469331⟩, 2469854), (⟨2469847, prime_2469847⟩, 2470370),
    (⟨2470339, prime_2470339⟩, 2470862), (⟨2470859, prime_2470859⟩, 2471382), (⟨2471383, prime_2471383⟩, 2471907),
    (⟨2471899, prime_2471899⟩, 2472423), (⟨2472403, prime_2472403⟩, 2472927), (⟨2472919, prime_2472919⟩, 2473443),
    (⟨2473441, prime_2473441⟩, 2473965), (⟨2473963, prime_2473963⟩, 2474487), (⟨2474431, prime_2474431⟩, 2474955),
    (⟨2474939, prime_2474939⟩, 2475463), (⟨2475439, prime_2475439⟩, 2475963), (⟨2475961, prime_2475961⟩, 2476485),
    (⟨2476469, prime_2476469⟩, 2476993), (⟨2476987, prime_2476987⟩, 2477511), (⟨2477471, prime_2477471⟩, 2477995),
    (⟨2477987, prime_2477987⟩, 2478511), (⟨2478479, prime_2478479⟩, 2479003), (⟨2478997, prime_2478997⟩, 2479521),
    (⟨2479513, prime_2479513⟩, 2480037), (⟨2480003, prime_2480003⟩, 2480527), (⟨2480509, prime_2480509⟩, 2481033),
    (⟨2481029, prime_2481029⟩, 2481554), (⟨2481517, prime_2481517⟩, 2482042), (⟨2482033, prime_2482033⟩, 2482558),
    (⟨2482553, prime_2482553⟩, 2483078), (⟨2483077, prime_2483077⟩, 2483602), (⟨2483603, prime_2483603⟩, 2484128)] (by decide +kernel)

theorem gapBatch074 : ∀ x : ℕ, 2484129 ≤ x → x ≤ 2508960 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 2484129 2508960 [
    (⟨2484127, prime_2484127⟩, 2484652), (⟨2484653, prime_2484653⟩, 2485178), (⟨2485169, prime_2485169⟩, 2485694),
    (⟨2485687, prime_2485687⟩, 2486212), (⟨2486203, prime_2486203⟩, 2486728), (⟨2486717, prime_2486717⟩, 2487242),
    (⟨2487229, prime_2487229⟩, 2487754), (⟨2487743, prime_2487743⟩, 2488268), (⟨2488267, prime_2488267⟩, 2488792),
    (⟨2488781, prime_2488781⟩, 2489306), (⟨2489287, prime_2489287⟩, 2489812), (⟨2489813, prime_2489813⟩, 2490338),
    (⟨2490337, prime_2490337⟩, 2490863), (⟨2490847, prime_2490847⟩, 2491373), (⟨2491369, prime_2491369⟩, 2491895),
    (⟨2491891, prime_2491891⟩, 2492417), (⟨2492417, prime_2492417⟩, 2492943), (⟨2492899, prime_2492899⟩, 2493425),
    (⟨2493419, prime_2493419⟩, 2493945), (⟨2493943, prime_2493943⟩, 2494469), (⟨2494469, prime_2494469⟩, 2494995),
    (⟨2494993, prime_2494993⟩, 2495519), (⟨2495509, prime_2495509⟩, 2496035), (⟨2496031, prime_2496031⟩, 2496557),
    (⟨2496553, prime_2496553⟩, 2497079), (⟨2497067, prime_2497067⟩, 2497593), (⟨2497591, prime_2497591⟩, 2498117),
    (⟨2498107, prime_2498107⟩, 2498633), (⟨2498603, prime_2498603⟩, 2499129), (⟨2499121, prime_2499121⟩, 2499647),
    (⟨2499643, prime_2499643⟩, 2500170), (⟨2500171, prime_2500171⟩, 2500698), (⟨2500679, prime_2500679⟩, 2501206),
    (⟨2501201, prime_2501201⟩, 2501728), (⟨2501699, prime_2501699⟩, 2502226), (⟨2502211, prime_2502211⟩, 2502738),
    (⟨2502733, prime_2502733⟩, 2503260), (⟨2503261, prime_2503261⟩, 2503788), (⟨2503759, prime_2503759⟩, 2504286),
    (⟨2504269, prime_2504269⟩, 2504796), (⟨2504791, prime_2504791⟩, 2505318), (⟨2505311, prime_2505311⟩, 2505838),
    (⟨2505829, prime_2505829⟩, 2506356), (⟨2506337, prime_2506337⟩, 2506864), (⟨2506859, prime_2506859⟩, 2507386),
    (⟨2507387, prime_2507387⟩, 2507914), (⟨2507909, prime_2507909⟩, 2508436), (⟨2508433, prime_2508433⟩, 2508960)] (by decide +kernel)

theorem gapBatch075 : ∀ x : ℕ, 2508961 ≤ x → x ≤ 2533821 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 2508961 2533821 [
    (⟨2508953, prime_2508953⟩, 2509480), (⟨2509433, prime_2509433⟩, 2509961), (⟨2509961, prime_2509961⟩, 2510489),
    (⟨2510477, prime_2510477⟩, 2511005), (⟨2511001, prime_2511001⟩, 2511529), (⟨2511521, prime_2511521⟩, 2512049),
    (⟨2512033, prime_2512033⟩, 2512561), (⟨2512561, prime_2512561⟩, 2513089), (⟨2513089, prime_2513089⟩, 2513617),
    (⟨2513617, prime_2513617⟩, 2514145), (⟨2514139, prime_2514139⟩, 2514667), (⟨2514661, prime_2514661⟩, 2515189),
    (⟨2515189, prime_2515189⟩, 2515717), (⟨2515703, prime_2515703⟩, 2516231), (⟨2516209, prime_2516209⟩, 2516737),
    (⟨2516713, prime_2516713⟩, 2517241), (⟨2517239, prime_2517239⟩, 2517767), (⟨2517761, prime_2517761⟩, 2518289),
    (⟨2518289, prime_2518289⟩, 2518817), (⟨2518793, prime_2518793⟩, 2519322), (⟨2519273, prime_2519273⟩, 2519802),
    (⟨2519801, prime_2519801⟩, 2520330), (⟨2520319, prime_2520319⟩, 2520848), (⟨2520841, prime_2520841⟩, 2521370),
    (⟨2521367, prime_2521367⟩, 2521896), (⟨2521847, prime_2521847⟩, 2522376), (⟨2522371, prime_2522371⟩, 2522900),
    (⟨2522881, prime_2522881⟩, 2523410), (⟨2523401, prime_2523401⟩, 2523930), (⟨2523931, prime_2523931⟩, 2524460),
    (⟨2524453, prime_2524453⟩, 2524982), (⟨2524979, prime_2524979⟩, 2525508), (⟨2525507, prime_2525507⟩, 2526036),
    (⟨2526037, prime_2526037⟩, 2526566), (⟨2526553, prime_2526553⟩, 2527082), (⟨2527069, prime_2527069⟩, 2527598),
    (⟨2527597, prime_2527597⟩, 2528126), (⟨2528077, prime_2528077⟩, 2528606), (⟨2528599, prime_2528599⟩, 2529129),
    (⟨2529101, prime_2529101⟩, 2529631), (⟨2529619, prime_2529619⟩, 2530149), (⟨2530141, prime_2530141⟩, 2530671),
    (⟨2530669, prime_2530669⟩, 2531199), (⟨2531197, prime_2531197⟩, 2531727), (⟨2531717, prime_2531717⟩, 2532247),
    (⟨2532241, prime_2532241⟩, 2532771), (⟨2532769, prime_2532769⟩, 2533299), (⟨2533291, prime_2533291⟩, 2533821)] (by decide +kernel)

theorem gapBatch076 : ∀ x : ℕ, 2533822 ≤ x → x ≤ 2558784 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 2533822 2558784 [
    (⟨2533813, prime_2533813⟩, 2534343), (⟨2534327, prime_2534327⟩, 2534857), (⟨2534843, prime_2534843⟩, 2535373),
    (⟨2535373, prime_2535373⟩, 2535903), (⟨2535901, prime_2535901⟩, 2536431), (⟨2536423, prime_2536423⟩, 2536953),
    (⟨2536943, prime_2536943⟩, 2537473), (⟨2537467, prime_2537467⟩, 2537997), (⟨2537987, prime_2537987⟩, 2538518),
    (⟨2538511, prime_2538511⟩, 2539042), (⟨2538983, prime_2538983⟩, 2539514), (⟨2539513, prime_2539513⟩, 2540044),
    (⟨2540033, prime_2540033⟩, 2540564), (⟨2540563, prime_2540563⟩, 2541094), (⟨2541089, prime_2541089⟩, 2541620),
    (⟨2541613, prime_2541613⟩, 2542144), (⟨2542139, prime_2542139⟩, 2542670), (⟨2542669, prime_2542669⟩, 2543200),
    (⟨2543201, prime_2543201⟩, 2543732), (⟨2543729, prime_2543729⟩, 2544260), (⟨2544253, prime_2544253⟩, 2544784),
    (⟨2544769, prime_2544769⟩, 2545300), (⟨2545271, prime_2545271⟩, 2545802), (⟨2545783, prime_2545783⟩, 2546314),
    (⟨2546293, prime_2546293⟩, 2546824), (⟨2546777, prime_2546777⟩, 2547308), (⟨2547271, prime_2547271⟩, 2547803),
    (⟨2547791, prime_2547791⟩, 2548323), (⟨2548319, prime_2548319⟩, 2548851), (⟨2548849, prime_2548849⟩, 2549381),
    (⟨2549381, prime_2549381⟩, 2549913), (⟨2549903, prime_2549903⟩, 2550435), (⟨2550407, prime_2550407⟩, 2550939),
    (⟨2550937, prime_2550937⟩, 2551469), (⟨2551469, prime_2551469⟩, 2552001), (⟨2551999, prime_2551999⟩, 2552531),
    (⟨2552531, prime_2552531⟩, 2553063), (⟨2553053, prime_2553053⟩, 2553585), (⟨2553559, prime_2553559⟩, 2554091),
    (⟨2554087, prime_2554087⟩, 2554619), (⟨2554589, prime_2554589⟩, 2555121), (⟨2555099, prime_2555099⟩, 2555631),
    (⟨2555629, prime_2555629⟩, 2556161), (⟨2556161, prime_2556161⟩, 2556693), (⟨2556689, prime_2556689⟩, 2557221),
    (⟨2557213, prime_2557213⟩, 2557746), (⟨2557741, prime_2557741⟩, 2558274), (⟨2558251, prime_2558251⟩, 2558784)] (by decide +kernel)

theorem gapBatch077 : ∀ x : ℕ, 2558785 ≤ x → x ≤ 2584034 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 2558785 2584034 [
    (⟨2558783, prime_2558783⟩, 2559316), (⟨2559313, prime_2559313⟩, 2559846), (⟨2559839, prime_2559839⟩, 2560372),
    (⟨2560373, prime_2560373⟩, 2560906), (⟨2560891, prime_2560891⟩, 2561424), (⟨2561423, prime_2561423⟩, 2561956),
    (⟨2561953, prime_2561953⟩, 2562486), (⟨2562467, prime_2562467⟩, 2563000), (⟨2562983, prime_2562983⟩, 2563516),
    (⟨2563507, prime_2563507⟩, 2564040), (⟨2564039, prime_2564039⟩, 2564572), (⟨2564567, prime_2564567⟩, 2565100),
    (⟨2565089, prime_2565089⟩, 2565622), (⟨2565611, prime_2565611⟩, 2566144), (⟨2566141, prime_2566141⟩, 2566674),
    (⟨2566673, prime_2566673⟩, 2567207), (⟨2567197, prime_2567197⟩, 2567731), (⟨2567729, prime_2567729⟩, 2568263),
    (⟨2568263, prime_2568263⟩, 2568797), (⟨2568793, prime_2568793⟩, 2569327), (⟨2569327, prime_2569327⟩, 2569861),
    (⟨2569841, prime_2569841⟩, 2570375), (⟨2570371, prime_2570371⟩, 2570905), (⟨2570903, prime_2570903⟩, 2571437),
    (⟨2571427, prime_2571427⟩, 2571961), (⟨2571953, prime_2571953⟩, 2572487), (⟨2572487, prime_2572487⟩, 2573021),
    (⟨2573003, prime_2573003⟩, 2573537), (⟨2573533, prime_2573533⟩, 2574067), (⟨2574059, prime_2574059⟩, 2574593),
    (⟨2574589, prime_2574589⟩, 2575123), (⟨2575123, prime_2575123⟩, 2575657), (⟨2575633, prime_2575633⟩, 2576167),
    (⟨2576159, prime_2576159⟩, 2576694), (⟨2576683, prime_2576683⟩, 2577218), (⟨2577203, prime_2577203⟩, 2577738),
    (⟨2577739, prime_2577739⟩, 2578274), (⟨2578273, prime_2578273⟩, 2578808), (⟨2578801, prime_2578801⟩, 2579336),
    (⟨2579333, prime_2579333⟩, 2579868), (⟨2579827, prime_2579827⟩, 2580362), (⟨2580341, prime_2580341⟩, 2580876),
    (⟨2580859, prime_2580859⟩, 2581394), (⟨2581393, prime_2581393⟩, 2581928), (⟨2581927, prime_2581927⟩, 2582462),
    (⟨2582443, prime_2582443⟩, 2582978), (⟨2582971, prime_2582971⟩, 2583506), (⟨2583499, prime_2583499⟩, 2584034)] (by decide +kernel)

end GrahamPrimeGaps.Part12
