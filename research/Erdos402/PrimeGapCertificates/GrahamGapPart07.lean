import GrahamGapCore

namespace GrahamPrimeGaps.Part07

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
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num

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

private theorem prime_683 : Nat.Prime 683 := by
  refine primeOfLucasCertificate 683 5 [(2, 1), (11, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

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

private theorem prime_743 : Nat.Prime 743 := by
  refine primeOfLucasCertificate 743 5 [(2, 1), (7, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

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

private theorem prime_809 : Nat.Prime 809 := by
  refine primeOfLucasCertificate 809 3 [(2, 3), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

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

private theorem prime_823 : Nat.Prime 823 := by
  refine primeOfLucasCertificate 823 3 [(2, 1), (3, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_859 : Nat.Prime 859 := by
  refine primeOfLucasCertificate 859 2 [(2, 1), (3, 1), (11, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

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

private theorem prime_953 : Nat.Prime 953 := by
  refine primeOfLucasCertificate 953 3 [(2, 3), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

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

private theorem prime_1009 : Nat.Prime 1009 := by
  refine primeOfLucasCertificate 1009 11 [(2, 4), (3, 2), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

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

private theorem prime_1061 : Nat.Prime 1061 := by
  refine primeOfLucasCertificate 1061 2 [(2, 2), (5, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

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

private theorem prime_1153 : Nat.Prime 1153 := by
  refine primeOfLucasCertificate 1153 5 [(2, 7), (3, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_1171 : Nat.Prime 1171 := by
  refine primeOfLucasCertificate 1171 2 [(2, 1), (3, 2), (5, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_1201 : Nat.Prime 1201 := by
  refine primeOfLucasCertificate 1201 11 [(2, 4), (3, 1), (5, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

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

private theorem prime_1277 : Nat.Prime 1277 := by
  refine primeOfLucasCertificate 1277 2 [(2, 2), (11, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_1319 : Nat.Prime 1319 := by
  refine primeOfLucasCertificate 1319 13 [(2, 1), (659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_659, by reduce_mod_char; decide⟩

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

private theorem prime_1367 : Nat.Prime 1367 := by
  refine primeOfLucasCertificate 1367 5 [(2, 1), (683, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_683, by reduce_mod_char; decide⟩

private theorem prime_1381 : Nat.Prime 1381 := by
  refine primeOfLucasCertificate 1381 2 [(2, 2), (3, 1), (5, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_1409 : Nat.Prime 1409 := by
  refine primeOfLucasCertificate 1409 3 [(2, 7), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_1423 : Nat.Prime 1423 := by
  refine primeOfLucasCertificate 1423 3 [(2, 1), (3, 2), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_1471 : Nat.Prime 1471 := by
  refine primeOfLucasCertificate 1471 6 [(2, 1), (3, 1), (5, 1), (7, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_1483 : Nat.Prime 1483 := by
  refine primeOfLucasCertificate 1483 2 [(2, 1), (3, 1), (13, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_1531 : Nat.Prime 1531 := by
  refine primeOfLucasCertificate 1531 2 [(2, 1), (3, 2), (5, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1543 : Nat.Prime 1543 := by
  refine primeOfLucasCertificate 1543 5 [(2, 1), (3, 1), (257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩

private theorem prime_1549 : Nat.Prime 1549 := by
  refine primeOfLucasCertificate 1549 2 [(2, 2), (3, 2), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1553 : Nat.Prime 1553 := by
  refine primeOfLucasCertificate 1553 3 [(2, 4), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_1613 : Nat.Prime 1613 := by
  refine primeOfLucasCertificate 1613 3 [(2, 2), (13, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1619 : Nat.Prime 1619 := by
  refine primeOfLucasCertificate 1619 2 [(2, 1), (809, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_809, by reduce_mod_char; decide⟩

private theorem prime_1667 : Nat.Prime 1667 := by
  refine primeOfLucasCertificate 1667 2 [(2, 1), (7, 2), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_1699 : Nat.Prime 1699 := by
  refine primeOfLucasCertificate 1699 3 [(2, 1), (3, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_1777 : Nat.Prime 1777 := by
  refine primeOfLucasCertificate 1777 5 [(2, 4), (3, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_1783 : Nat.Prime 1783 := by
  refine primeOfLucasCertificate 1783 10 [(2, 1), (3, 4), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_1787 : Nat.Prime 1787 := by
  refine primeOfLucasCertificate 1787 2 [(2, 1), (19, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_1801 : Nat.Prime 1801 := by
  refine primeOfLucasCertificate 1801 11 [(2, 3), (3, 2), (5, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

private theorem prime_1847 : Nat.Prime 1847 := by
  refine primeOfLucasCertificate 1847 5 [(2, 1), (13, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_1867 : Nat.Prime 1867 := by
  refine primeOfLucasCertificate 1867 2 [(2, 1), (3, 1), (311, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_311, by reduce_mod_char; decide⟩

private theorem prime_1871 : Nat.Prime 1871 := by
  refine primeOfLucasCertificate 1871 14 [(2, 1), (5, 1), (11, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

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

private theorem prime_1901 : Nat.Prime 1901 := by
  refine primeOfLucasCertificate 1901 2 [(2, 2), (5, 2), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_1907 : Nat.Prime 1907 := by
  refine primeOfLucasCertificate 1907 2 [(2, 1), (953, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_953, by reduce_mod_char; decide⟩

private theorem prime_1949 : Nat.Prime 1949 := by
  refine primeOfLucasCertificate 1949 2 [(2, 2), (487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_487, by reduce_mod_char; decide⟩

private theorem prime_2003 : Nat.Prime 2003 := by
  refine primeOfLucasCertificate 2003 5 [(2, 1), (7, 1), (11, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_2069 : Nat.Prime 2069 := by
  refine primeOfLucasCertificate 2069 2 [(2, 2), (11, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2087 : Nat.Prime 2087 := by
  refine primeOfLucasCertificate 2087 5 [(2, 1), (7, 1), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_2089 : Nat.Prime 2089 := by
  refine primeOfLucasCertificate 2089 7 [(2, 3), (3, 2), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_2141 : Nat.Prime 2141 := by
  refine primeOfLucasCertificate 2141 2 [(2, 2), (5, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_2179 : Nat.Prime 2179 := by
  refine primeOfLucasCertificate 2179 7 [(2, 1), (3, 2), (11, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_2207 : Nat.Prime 2207 := by
  refine primeOfLucasCertificate 2207 5 [(2, 1), (1103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1103, by reduce_mod_char; decide⟩

private theorem prime_2243 : Nat.Prime 2243 := by
  refine primeOfLucasCertificate 2243 2 [(2, 1), (19, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_2269 : Nat.Prime 2269 := by
  refine primeOfLucasCertificate 2269 2 [(2, 2), (3, 4), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_2273 : Nat.Prime 2273 := by
  refine primeOfLucasCertificate 2273 3 [(2, 5), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_2347 : Nat.Prime 2347 := by
  refine primeOfLucasCertificate 2347 3 [(2, 1), (3, 1), (17, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_2357 : Nat.Prime 2357 := by
  refine primeOfLucasCertificate 2357 2 [(2, 2), (19, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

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

private theorem prime_2531 : Nat.Prime 2531 := by
  refine primeOfLucasCertificate 2531 2 [(2, 1), (5, 1), (11, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_2617 : Nat.Prime 2617 := by
  refine primeOfLucasCertificate 2617 5 [(2, 3), (3, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_2657 : Nat.Prime 2657 := by
  refine primeOfLucasCertificate 2657 3 [(2, 5), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_2713 : Nat.Prime 2713 := by
  refine primeOfLucasCertificate 2713 5 [(2, 3), (3, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_2803 : Nat.Prime 2803 := by
  refine primeOfLucasCertificate 2803 2 [(2, 1), (3, 1), (467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_467, by reduce_mod_char; decide⟩

private theorem prime_2819 : Nat.Prime 2819 := by
  refine primeOfLucasCertificate 2819 2 [(2, 1), (1409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1409, by reduce_mod_char; decide⟩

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

private theorem prime_3011 : Nat.Prime 3011 := by
  refine primeOfLucasCertificate 3011 2 [(2, 1), (5, 1), (7, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_3463 : Nat.Prime 3463 := by
  refine primeOfLucasCertificate 3463 3 [(2, 1), (3, 1), (577, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_577, by reduce_mod_char; decide⟩

private theorem prime_3491 : Nat.Prime 3491 := by
  refine primeOfLucasCertificate 3491 2 [(2, 1), (5, 1), (349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩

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

private theorem prime_3659 : Nat.Prime 3659 := by
  refine primeOfLucasCertificate 3659 2 [(2, 1), (31, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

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

private theorem prime_3727 : Nat.Prime 3727 := by
  refine primeOfLucasCertificate 3727 3 [(2, 1), (3, 4), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_3739 : Nat.Prime 3739 := by
  refine primeOfLucasCertificate 3739 7 [(2, 1), (3, 1), (7, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_3779 : Nat.Prime 3779 := by
  refine primeOfLucasCertificate 3779 2 [(2, 1), (1889, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1889, by reduce_mod_char; decide⟩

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

private theorem prime_3967 : Nat.Prime 3967 := by
  refine primeOfLucasCertificate 3967 6 [(2, 1), (3, 1), (661, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_661, by reduce_mod_char; decide⟩

private theorem prime_4007 : Nat.Prime 4007 := by
  refine primeOfLucasCertificate 4007 5 [(2, 1), (2003, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2003, by reduce_mod_char; decide⟩

private theorem prime_4057 : Nat.Prime 4057 := by
  refine primeOfLucasCertificate 4057 5 [(2, 3), (3, 1), (13, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_4093 : Nat.Prime 4093 := by
  refine primeOfLucasCertificate 4093 2 [(2, 2), (3, 1), (11, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_4139 : Nat.Prime 4139 := by
  refine primeOfLucasCertificate 4139 2 [(2, 1), (2069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2069, by reduce_mod_char; decide⟩

private theorem prime_4229 : Nat.Prime 4229 := by
  refine primeOfLucasCertificate 4229 2 [(2, 2), (7, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_4283 : Nat.Prime 4283 := by
  refine primeOfLucasCertificate 4283 2 [(2, 1), (2141, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2141, by reduce_mod_char; decide⟩

private theorem prime_4567 : Nat.Prime 4567 := by
  refine primeOfLucasCertificate 4567 3 [(2, 1), (3, 1), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_4591 : Nat.Prime 4591 := by
  refine primeOfLucasCertificate 4591 11 [(2, 1), (3, 3), (5, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_4597 : Nat.Prime 4597 := by
  refine primeOfLucasCertificate 4597 5 [(2, 2), (3, 1), (383, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_383, by reduce_mod_char; decide⟩

private theorem prime_4789 : Nat.Prime 4789 := by
  refine primeOfLucasCertificate 4789 2 [(2, 2), (3, 2), (7, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_4793 : Nat.Prime 4793 := by
  refine primeOfLucasCertificate 4793 3 [(2, 3), (599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_599, by reduce_mod_char; decide⟩

private theorem prime_4871 : Nat.Prime 4871 := by
  refine primeOfLucasCertificate 4871 11 [(2, 1), (5, 1), (487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_487, by reduce_mod_char; decide⟩

private theorem prime_5023 : Nat.Prime 5023 := by
  refine primeOfLucasCertificate 5023 3 [(2, 1), (3, 4), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_5039 : Nat.Prime 5039 := by
  refine primeOfLucasCertificate 5039 11 [(2, 1), (11, 1), (229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩

private theorem prime_5059 : Nat.Prime 5059 := by
  refine primeOfLucasCertificate 5059 2 [(2, 1), (3, 2), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_5107 : Nat.Prime 5107 := by
  refine primeOfLucasCertificate 5107 2 [(2, 1), (3, 1), (23, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_5167 : Nat.Prime 5167 := by
  refine primeOfLucasCertificate 5167 6 [(2, 1), (3, 2), (7, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_5273 : Nat.Prime 5273 := by
  refine primeOfLucasCertificate 5273 3 [(2, 3), (659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_659, by reduce_mod_char; decide⟩

private theorem prime_5297 : Nat.Prime 5297 := by
  refine primeOfLucasCertificate 5297 3 [(2, 4), (331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_331, by reduce_mod_char; decide⟩

private theorem prime_5309 : Nat.Prime 5309 := by
  refine primeOfLucasCertificate 5309 2 [(2, 2), (1327, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1327, by reduce_mod_char; decide⟩

private theorem prime_5381 : Nat.Prime 5381 := by
  refine primeOfLucasCertificate 5381 3 [(2, 2), (5, 1), (269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩

private theorem prime_5471 : Nat.Prime 5471 := by
  refine primeOfLucasCertificate 5471 7 [(2, 1), (5, 1), (547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_547, by reduce_mod_char; decide⟩

private theorem prime_5477 : Nat.Prime 5477 := by
  refine primeOfLucasCertificate 5477 2 [(2, 2), (37, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_5521 : Nat.Prime 5521 := by
  refine primeOfLucasCertificate 5521 11 [(2, 4), (3, 1), (5, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_5569 : Nat.Prime 5569 := by
  refine primeOfLucasCertificate 5569 13 [(2, 6), (3, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_5639 : Nat.Prime 5639 := by
  refine primeOfLucasCertificate 5639 7 [(2, 1), (2819, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2819, by reduce_mod_char; decide⟩

private theorem prime_5701 : Nat.Prime 5701 := by
  refine primeOfLucasCertificate 5701 2 [(2, 2), (3, 1), (5, 2), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_5981 : Nat.Prime 5981 := by
  refine primeOfLucasCertificate 5981 3 [(2, 2), (5, 1), (13, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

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

private theorem prime_6053 : Nat.Prime 6053 := by
  refine primeOfLucasCertificate 6053 2 [(2, 2), (17, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_6067 : Nat.Prime 6067 := by
  refine primeOfLucasCertificate 6067 2 [(2, 1), (3, 2), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_6197 : Nat.Prime 6197 := by
  refine primeOfLucasCertificate 6197 2 [(2, 2), (1549, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1549, by reduce_mod_char; decide⟩

private theorem prime_6263 : Nat.Prime 6263 := by
  refine primeOfLucasCertificate 6263 5 [(2, 1), (31, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_6361 : Nat.Prime 6361 := by
  refine primeOfLucasCertificate 6361 19 [(2, 3), (3, 1), (5, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_6791 : Nat.Prime 6791 := by
  refine primeOfLucasCertificate 6791 7 [(2, 1), (5, 1), (7, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_6961 : Nat.Prime 6961 := by
  refine primeOfLucasCertificate 6961 13 [(2, 4), (3, 1), (5, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_7027 : Nat.Prime 7027 := by
  refine primeOfLucasCertificate 7027 2 [(2, 1), (3, 1), (1171, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1171, by reduce_mod_char; decide⟩

private theorem prime_7459 : Nat.Prime 7459 := by
  refine primeOfLucasCertificate 7459 2 [(2, 1), (3, 1), (11, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_7621 : Nat.Prime 7621 := by
  refine primeOfLucasCertificate 7621 2 [(2, 2), (3, 1), (5, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_8317 : Nat.Prime 8317 := by
  refine primeOfLucasCertificate 8317 6 [(2, 2), (3, 3), (7, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_8389 : Nat.Prime 8389 := by
  refine primeOfLucasCertificate 8389 6 [(2, 2), (3, 2), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_8429 : Nat.Prime 8429 := by
  refine primeOfLucasCertificate 8429 2 [(2, 2), (7, 2), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_8539 : Nat.Prime 8539 := by
  refine primeOfLucasCertificate 8539 2 [(2, 1), (3, 1), (1423, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1423, by reduce_mod_char; decide⟩

private theorem prime_9091 : Nat.Prime 9091 := by
  refine primeOfLucasCertificate 9091 3 [(2, 1), (3, 2), (5, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_9377 : Nat.Prime 9377 := by
  refine primeOfLucasCertificate 9377 3 [(2, 5), (293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩

private theorem prime_9679 : Nat.Prime 9679 := by
  refine primeOfLucasCertificate 9679 3 [(2, 1), (3, 1), (1613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1613, by reduce_mod_char; decide⟩

private theorem prime_9743 : Nat.Prime 9743 := by
  refine primeOfLucasCertificate 9743 5 [(2, 1), (4871, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_4871, by reduce_mod_char; decide⟩

private theorem prime_10391 : Nat.Prime 10391 := by
  refine primeOfLucasCertificate 10391 19 [(2, 1), (5, 1), (1039, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1039, by reduce_mod_char; decide⟩

private theorem prime_11701 : Nat.Prime 11701 := by
  refine primeOfLucasCertificate 11701 6 [(2, 2), (3, 2), (5, 2), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_11867 : Nat.Prime 11867 := by
  refine primeOfLucasCertificate 11867 2 [(2, 1), (17, 1), (349, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_349, by reduce_mod_char; decide⟩

private theorem prime_11933 : Nat.Prime 11933 := by
  refine primeOfLucasCertificate 11933 2 [(2, 2), (19, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_11941 : Nat.Prime 11941 := by
  refine primeOfLucasCertificate 11941 10 [(2, 2), (3, 1), (5, 1), (199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩

private theorem prime_12277 : Nat.Prime 12277 := by
  refine primeOfLucasCertificate 12277 2 [(2, 2), (3, 2), (11, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_12527 : Nat.Prime 12527 := by
  refine primeOfLucasCertificate 12527 5 [(2, 1), (6263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_6263, by reduce_mod_char; decide⟩

private theorem prime_12889 : Nat.Prime 12889 := by
  refine primeOfLucasCertificate 12889 13 [(2, 3), (3, 2), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_12893 : Nat.Prime 12893 := by
  refine primeOfLucasCertificate 12893 3 [(2, 2), (11, 1), (293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩

private theorem prime_13763 : Nat.Prime 13763 := by
  refine primeOfLucasCertificate 13763 2 [(2, 1), (7, 1), (983, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_983, by reduce_mod_char; decide⟩

private theorem prime_14143 : Nat.Prime 14143 := by
  refine primeOfLucasCertificate 14143 3 [(2, 1), (3, 1), (2357, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2357, by reduce_mod_char; decide⟩

private theorem prime_14327 : Nat.Prime 14327 := by
  refine primeOfLucasCertificate 14327 5 [(2, 1), (13, 1), (19, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_14543 : Nat.Prime 14543 := by
  refine primeOfLucasCertificate 14543 5 [(2, 1), (11, 1), (661, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_661, by reduce_mod_char; decide⟩

private theorem prime_14969 : Nat.Prime 14969 := by
  refine primeOfLucasCertificate 14969 3 [(2, 3), (1871, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1871, by reduce_mod_char; decide⟩

private theorem prime_15073 : Nat.Prime 15073 := by
  refine primeOfLucasCertificate 15073 5 [(2, 5), (3, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_15149 : Nat.Prime 15149 := by
  refine primeOfLucasCertificate 15149 2 [(2, 2), (7, 1), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_15581 : Nat.Prime 15581 := by
  refine primeOfLucasCertificate 15581 2 [(2, 2), (5, 1), (19, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_15641 : Nat.Prime 15641 := by
  refine primeOfLucasCertificate 15641 3 [(2, 3), (5, 1), (17, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_15667 : Nat.Prime 15667 := by
  refine primeOfLucasCertificate 15667 2 [(2, 1), (3, 1), (7, 1), (373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_373, by reduce_mod_char; decide⟩

private theorem prime_15797 : Nat.Prime 15797 := by
  refine primeOfLucasCertificate 15797 2 [(2, 2), (11, 1), (359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩

private theorem prime_16561 : Nat.Prime 16561 := by
  refine primeOfLucasCertificate 16561 7 [(2, 4), (3, 2), (5, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_17137 : Nat.Prime 17137 := by
  refine primeOfLucasCertificate 17137 5 [(2, 4), (3, 2), (7, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_17657 : Nat.Prime 17657 := by
  refine primeOfLucasCertificate 17657 3 [(2, 3), (2207, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2207, by reduce_mod_char; decide⟩

private theorem prime_18269 : Nat.Prime 18269 := by
  refine primeOfLucasCertificate 18269 2 [(2, 2), (4567, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_4567, by reduce_mod_char; decide⟩

private theorem prime_18397 : Nat.Prime 18397 := by
  refine primeOfLucasCertificate 18397 6 [(2, 2), (3, 2), (7, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_18517 : Nat.Prime 18517 := by
  refine primeOfLucasCertificate 18517 6 [(2, 2), (3, 1), (1543, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1543, by reduce_mod_char; decide⟩

private theorem prime_18671 : Nat.Prime 18671 := by
  refine primeOfLucasCertificate 18671 7 [(2, 1), (5, 1), (1867, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1867, by reduce_mod_char; decide⟩

private theorem prime_18913 : Nat.Prime 18913 := by
  refine primeOfLucasCertificate 18913 7 [(2, 5), (3, 1), (197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩

private theorem prime_19603 : Nat.Prime 19603 := by
  refine primeOfLucasCertificate 19603 2 [(2, 1), (3, 4), (11, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_21319 : Nat.Prime 21319 := by
  refine primeOfLucasCertificate 21319 14 [(2, 1), (3, 1), (11, 1), (17, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_21407 : Nat.Prime 21407 := by
  refine primeOfLucasCertificate 21407 5 [(2, 1), (7, 1), (11, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_21589 : Nat.Prime 21589 := by
  refine primeOfLucasCertificate 21589 2 [(2, 2), (3, 1), (7, 1), (257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩

private theorem prime_21851 : Nat.Prime 21851 := by
  refine primeOfLucasCertificate 21851 6 [(2, 1), (5, 2), (19, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_23447 : Nat.Prime 23447 := by
  refine primeOfLucasCertificate 23447 5 [(2, 1), (19, 1), (617, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_617, by reduce_mod_char; decide⟩

private theorem prime_24029 : Nat.Prime 24029 := by
  refine primeOfLucasCertificate 24029 2 [(2, 2), (6007, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_6007, by reduce_mod_char; decide⟩

private theorem prime_25121 : Nat.Prime 25121 := by
  refine primeOfLucasCertificate 25121 3 [(2, 5), (5, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_26921 : Nat.Prime 26921 := by
  refine primeOfLucasCertificate 26921 13 [(2, 3), (5, 1), (673, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_673, by reduce_mod_char; decide⟩

private theorem prime_27917 : Nat.Prime 27917 := by
  refine primeOfLucasCertificate 27917 2 [(2, 2), (7, 1), (997, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_997, by reduce_mod_char; decide⟩

private theorem prime_27983 : Nat.Prime 27983 := by
  refine primeOfLucasCertificate 27983 5 [(2, 1), (17, 1), (823, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_823, by reduce_mod_char; decide⟩

private theorem prime_28961 : Nat.Prime 28961 := by
  refine primeOfLucasCertificate 28961 3 [(2, 5), (5, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_30269 : Nat.Prime 30269 := by
  refine primeOfLucasCertificate 30269 3 [(2, 2), (7, 1), (23, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_30313 : Nat.Prime 30313 := by
  refine primeOfLucasCertificate 30313 5 [(2, 3), (3, 2), (421, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_421, by reduce_mod_char; decide⟩

private theorem prime_31357 : Nat.Prime 31357 := by
  refine primeOfLucasCertificate 31357 2 [(2, 2), (3, 2), (13, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_33083 : Nat.Prime 33083 := by
  refine primeOfLucasCertificate 33083 2 [(2, 1), (7, 1), (17, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_35747 : Nat.Prime 35747 := by
  refine primeOfLucasCertificate 35747 2 [(2, 1), (61, 1), (293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_293, by reduce_mod_char; decide⟩

private theorem prime_36209 : Nat.Prime 36209 := by
  refine primeOfLucasCertificate 36209 3 [(2, 4), (31, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_41117 : Nat.Prime 41117 := by
  refine primeOfLucasCertificate 41117 2 [(2, 2), (19, 1), (541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_541, by reduce_mod_char; decide⟩

private theorem prime_42473 : Nat.Prime 42473 := by
  refine primeOfLucasCertificate 42473 3 [(2, 3), (5309, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5309, by reduce_mod_char; decide⟩

private theorem prime_42793 : Nat.Prime 42793 := by
  refine primeOfLucasCertificate 42793 5 [(2, 3), (3, 1), (1783, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1783, by reduce_mod_char; decide⟩

private theorem prime_44131 : Nat.Prime 44131 := by
  refine primeOfLucasCertificate 44131 2 [(2, 1), (3, 1), (5, 1), (1471, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1471, by reduce_mod_char; decide⟩

private theorem prime_44263 : Nat.Prime 44263 := by
  refine primeOfLucasCertificate 44263 3 [(2, 1), (3, 2), (2459, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2459, by reduce_mod_char; decide⟩

private theorem prime_46751 : Nat.Prime 46751 := by
  refine primeOfLucasCertificate 46751 11 [(2, 1), (5, 3), (11, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_49697 : Nat.Prime 49697 := by
  refine primeOfLucasCertificate 49697 3 [(2, 5), (1553, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1553, by reduce_mod_char; decide⟩

private theorem prime_51907 : Nat.Prime 51907 := by
  refine primeOfLucasCertificate 51907 11 [(2, 1), (3, 1), (41, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_55691 : Nat.Prime 55691 := by
  refine primeOfLucasCertificate 55691 2 [(2, 1), (5, 1), (5569, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5569, by reduce_mod_char; decide⟩

private theorem prime_56249 : Nat.Prime 56249 := by
  refine primeOfLucasCertificate 56249 3 [(2, 3), (79, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_58771 : Nat.Prime 58771 := by
  refine primeOfLucasCertificate 58771 11 [(2, 1), (3, 2), (5, 1), (653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_653, by reduce_mod_char; decide⟩

private theorem prime_60101 : Nat.Prime 60101 := by
  refine primeOfLucasCertificate 60101 3 [(2, 2), (5, 2), (601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_601, by reduce_mod_char; decide⟩

private theorem prime_60611 : Nat.Prime 60611 := by
  refine primeOfLucasCertificate 60611 10 [(2, 1), (5, 1), (11, 1), (19, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_65269 : Nat.Prime 65269 := by
  refine primeOfLucasCertificate 65269 2 [(2, 2), (3, 2), (7, 2), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_73553 : Nat.Prime 73553 := by
  refine primeOfLucasCertificate 73553 3 [(2, 4), (4597, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_4597, by reduce_mod_char; decide⟩

private theorem prime_73589 : Nat.Prime 73589 := by
  refine primeOfLucasCertificate 73589 2 [(2, 2), (18397, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_18397, by reduce_mod_char; decide⟩

private theorem prime_74201 : Nat.Prime 74201 := by
  refine primeOfLucasCertificate 74201 6 [(2, 3), (5, 2), (7, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_74869 : Nat.Prime 74869 := by
  refine primeOfLucasCertificate 74869 2 [(2, 2), (3, 1), (17, 1), (367, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_367, by reduce_mod_char; decide⟩

private theorem prime_75017 : Nat.Prime 75017 := by
  refine primeOfLucasCertificate 75017 3 [(2, 3), (9377, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_9377, by reduce_mod_char; decide⟩

private theorem prime_76369 : Nat.Prime 76369 := by
  refine primeOfLucasCertificate 76369 11 [(2, 4), (3, 1), (37, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_76423 : Nat.Prime 76423 := by
  refine primeOfLucasCertificate 76423 5 [(2, 1), (3, 1), (47, 1), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_76679 : Nat.Prime 76679 := by
  refine primeOfLucasCertificate 76679 7 [(2, 1), (7, 1), (5477, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_5477, by reduce_mod_char; decide⟩

private theorem prime_76753 : Nat.Prime 76753 := by
  refine primeOfLucasCertificate 76753 5 [(2, 4), (3, 2), (13, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_77377 : Nat.Prime 77377 := by
  refine primeOfLucasCertificate 77377 5 [(2, 6), (3, 1), (13, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_77543 : Nat.Prime 77543 := by
  refine primeOfLucasCertificate 77543 5 [(2, 1), (137, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_78487 : Nat.Prime 78487 := by
  refine primeOfLucasCertificate 78487 3 [(2, 1), (3, 1), (103, 1), (127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩

private theorem prime_80713 : Nat.Prime 80713 := by
  refine primeOfLucasCertificate 80713 5 [(2, 3), (3, 2), (19, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_82891 : Nat.Prime 82891 := by
  refine primeOfLucasCertificate 82891 2 [(2, 1), (3, 3), (5, 1), (307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_307, by reduce_mod_char; decide⟩

private theorem prime_103811 : Nat.Prime 103811 := by
  refine primeOfLucasCertificate 103811 2 [(2, 1), (5, 1), (7, 1), (1483, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1483, by reduce_mod_char; decide⟩

private theorem prime_113947 : Nat.Prime 113947 := by
  refine primeOfLucasCertificate 113947 2 [(2, 1), (3, 1), (7, 1), (2713, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2713, by reduce_mod_char; decide⟩

private theorem prime_114277 : Nat.Prime 114277 := by
  refine primeOfLucasCertificate 114277 2 [(2, 2), (3, 1), (89, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_146891 : Nat.Prime 146891 := by
  refine primeOfLucasCertificate 146891 2 [(2, 1), (5, 1), (37, 1), (397, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_397, by reduce_mod_char; decide⟩

private theorem prime_148403 : Nat.Prime 148403 := by
  refine primeOfLucasCertificate 148403 2 [(2, 1), (74201, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_74201, by reduce_mod_char; decide⟩

private theorem prime_149561 : Nat.Prime 149561 := by
  refine primeOfLucasCertificate 149561 3 [(2, 3), (5, 1), (3739, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3739, by reduce_mod_char; decide⟩

private theorem prime_181789 : Nat.Prime 181789 := by
  refine primeOfLucasCertificate 181789 2 [(2, 2), (3, 1), (15149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_15149, by reduce_mod_char; decide⟩

private theorem prime_182011 : Nat.Prime 182011 := by
  refine primeOfLucasCertificate 182011 3 [(2, 1), (3, 1), (5, 1), (6067, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_6067, by reduce_mod_char; decide⟩

private theorem prime_184117 : Nat.Prime 184117 := by
  refine primeOfLucasCertificate 184117 2 [(2, 2), (3, 1), (67, 1), (229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩

private theorem prime_187303 : Nat.Prime 187303 := by
  refine primeOfLucasCertificate 187303 10 [(2, 1), (3, 1), (19, 1), (31, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_188143 : Nat.Prime 188143 := by
  refine primeOfLucasCertificate 188143 3 [(2, 1), (3, 1), (31357, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31357, by reduce_mod_char; decide⟩

private theorem prime_219959 : Nat.Prime 219959 := by
  refine primeOfLucasCertificate 219959 11 [(2, 1), (71, 1), (1549, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_1549, by reduce_mod_char; decide⟩

private theorem prime_223037 : Nat.Prime 223037 := by
  refine primeOfLucasCertificate 223037 2 [(2, 2), (11, 1), (37, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_294793 : Nat.Prime 294793 := by
  refine primeOfLucasCertificate 294793 10 [(2, 3), (3, 1), (71, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_296377 : Nat.Prime 296377 := by
  refine primeOfLucasCertificate 296377 5 [(2, 3), (3, 1), (53, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_297457 : Nat.Prime 297457 := by
  refine primeOfLucasCertificate 297457 7 [(2, 4), (3, 1), (6197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_6197, by reduce_mod_char; decide⟩

private theorem prime_299477 : Nat.Prime 299477 := by
  refine primeOfLucasCertificate 299477 2 [(2, 2), (74869, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_74869, by reduce_mod_char; decide⟩

private theorem prime_302173 : Nat.Prime 302173 := by
  refine primeOfLucasCertificate 302173 2 [(2, 2), (3, 1), (13, 2), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_304153 : Nat.Prime 304153 := by
  refine primeOfLucasCertificate 304153 7 [(2, 3), (3, 1), (19, 1), (23, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_305477 : Nat.Prime 305477 := by
  refine primeOfLucasCertificate 305477 2 [(2, 2), (76369, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_76369, by reduce_mod_char; decide⟩

private theorem prime_308467 : Nat.Prime 308467 := by
  refine primeOfLucasCertificate 308467 2 [(2, 1), (3, 2), (17137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17137, by reduce_mod_char; decide⟩

private theorem prime_309433 : Nat.Prime 309433 := by
  refine primeOfLucasCertificate 309433 5 [(2, 3), (3, 1), (12893, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_12893, by reduce_mod_char; decide⟩

private theorem prime_313721 : Nat.Prime 313721 := by
  refine primeOfLucasCertificate 313721 3 [(2, 3), (5, 1), (11, 1), (23, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_441319 : Nat.Prime 441319 := by
  refine primeOfLucasCertificate 441319 7 [(2, 1), (3, 1), (73553, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_73553, by reduce_mod_char; decide⟩

private theorem prime_443059 : Nat.Prime 443059 := by
  refine primeOfLucasCertificate 443059 2 [(2, 1), (3, 1), (7, 2), (11, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_444029 : Nat.Prime 444029 := by
  refine primeOfLucasCertificate 444029 2 [(2, 2), (13, 1), (8539, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_8539, by reduce_mod_char; decide⟩

private theorem prime_450103 : Nat.Prime 450103 := by
  refine primeOfLucasCertificate 450103 5 [(2, 1), (3, 1), (75017, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_75017, by reduce_mod_char; decide⟩

private theorem prime_450649 : Nat.Prime 450649 := by
  refine primeOfLucasCertificate 450649 21 [(2, 3), (3, 2), (11, 1), (569, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_569, by reduce_mod_char; decide⟩

private theorem prime_458317 : Nat.Prime 458317 := by
  refine primeOfLucasCertificate 458317 5 [(2, 2), (3, 2), (29, 1), (439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩

private theorem prime_459427 : Nat.Prime 459427 := by
  refine primeOfLucasCertificate 459427 2 [(2, 1), (3, 1), (11, 1), (6961, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_6961, by reduce_mod_char; decide⟩

private theorem prime_882851 : Nat.Prime 882851 := by
  refine primeOfLucasCertificate 882851 6 [(2, 1), (5, 2), (17657, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17657, by reduce_mod_char; decide⟩

private theorem prime_888059 : Nat.Prime 888059 := by
  refine primeOfLucasCertificate 888059 2 [(2, 1), (444029, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_444029, by reduce_mod_char; decide⟩

private theorem prime_909833 : Nat.Prime 909833 := by
  refine primeOfLucasCertificate 909833 5 [(2, 3), (7, 2), (11, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_913103 : Nat.Prime 913103 := by
  refine primeOfLucasCertificate 913103 5 [(2, 1), (19, 1), (24029, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_24029, by reduce_mod_char; decide⟩

private theorem prime_915539 : Nat.Prime 915539 := by
  refine primeOfLucasCertificate 915539 2 [(2, 1), (13, 1), (23, 1), (1531, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_1531, by reduce_mod_char; decide⟩

private theorem prime_927191 : Nat.Prime 927191 := by
  refine primeOfLucasCertificate 927191 13 [(2, 1), (5, 1), (11, 1), (8429, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_8429, by reduce_mod_char; decide⟩

private theorem prime_928079 : Nat.Prime 928079 := by
  refine primeOfLucasCertificate 928079 19 [(2, 1), (31, 1), (14969, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_14969, by reduce_mod_char; decide⟩

private theorem prime_930071 : Nat.Prime 930071 := by
  refine primeOfLucasCertificate 930071 7 [(2, 1), (5, 1), (17, 1), (5471, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_5471, by reduce_mod_char; decide⟩

private theorem prime_932513 : Nat.Prime 932513 := by
  refine primeOfLucasCertificate 932513 3 [(2, 5), (7, 1), (23, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_934079 : Nat.Prime 934079 := by
  refine primeOfLucasCertificate 934079 11 [(2, 1), (19, 1), (47, 1), (523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_523, by reduce_mod_char; decide⟩

private theorem prime_935639 : Nat.Prime 935639 := by
  refine primeOfLucasCertificate 935639 11 [(2, 1), (11, 1), (71, 1), (599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_599, by reduce_mod_char; decide⟩

private theorem prime_1758797 : Nat.Prime 1758797 := by
  refine primeOfLucasCertificate 1758797 2 [(2, 2), (13, 1), (149, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_1759231 : Nat.Prime 1759231 := by
  refine primeOfLucasCertificate 1759231 6 [(2, 1), (3, 2), (5, 1), (11, 1), (1777, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1777, by reduce_mod_char; decide⟩

private theorem prime_1759673 : Nat.Prime 1759673 := by
  refine primeOfLucasCertificate 1759673 3 [(2, 3), (219959, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_219959, by reduce_mod_char; decide⟩

private theorem prime_1760113 : Nat.Prime 1760113 := by
  refine primeOfLucasCertificate 1760113 5 [(2, 4), (3, 2), (17, 1), (719, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_719, by reduce_mod_char; decide⟩

private theorem prime_1760533 : Nat.Prime 1760533 := by
  refine primeOfLucasCertificate 1760533 2 [(2, 2), (3, 1), (29, 1), (5059, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_5059, by reduce_mod_char; decide⟩

private theorem prime_1760959 : Nat.Prime 1760959 := by
  refine primeOfLucasCertificate 1760959 13 [(2, 1), (3, 2), (19, 2), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_1761379 : Nat.Prime 1761379 := by
  refine primeOfLucasCertificate 1761379 3 [(2, 1), (3, 1), (163, 1), (1801, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩
  · exact ⟨prime_1801, by reduce_mod_char; decide⟩

private theorem prime_1761821 : Nat.Prime 1761821 := by
  refine primeOfLucasCertificate 1761821 2 [(2, 2), (5, 1), (137, 1), (643, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩
  · exact ⟨prime_643, by reduce_mod_char; decide⟩

private theorem prime_1762261 : Nat.Prime 1762261 := by
  refine primeOfLucasCertificate 1762261 2 [(2, 2), (3, 1), (5, 1), (23, 1), (1277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_1277, by reduce_mod_char; decide⟩

private theorem prime_1762693 : Nat.Prime 1762693 := by
  refine primeOfLucasCertificate 1762693 2 [(2, 2), (3, 1), (146891, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_146891, by reduce_mod_char; decide⟩

private theorem prime_1763131 : Nat.Prime 1763131 := by
  refine primeOfLucasCertificate 1763131 3 [(2, 1), (3, 1), (5, 1), (58771, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_58771, by reduce_mod_char; decide⟩

private theorem prime_1763551 : Nat.Prime 1763551 := by
  refine primeOfLucasCertificate 1763551 3 [(2, 1), (3, 2), (5, 2), (3919, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3919, by reduce_mod_char; decide⟩

private theorem prime_1763981 : Nat.Prime 1763981 := by
  refine primeOfLucasCertificate 1763981 2 [(2, 2), (5, 1), (89, 1), (991, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_991, by reduce_mod_char; decide⟩

private theorem prime_1764407 : Nat.Prime 1764407 := by
  refine primeOfLucasCertificate 1764407 5 [(2, 1), (7, 1), (193, 1), (653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩
  · exact ⟨prime_653, by reduce_mod_char; decide⟩

private theorem prime_1764839 : Nat.Prime 1764839 := by
  refine primeOfLucasCertificate 1764839 13 [(2, 1), (17, 1), (51907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_51907, by reduce_mod_char; decide⟩

private theorem prime_1765277 : Nat.Prime 1765277 := by
  refine primeOfLucasCertificate 1765277 2 [(2, 2), (441319, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_441319, by reduce_mod_char; decide⟩

private theorem prime_1765703 : Nat.Prime 1765703 := by
  refine primeOfLucasCertificate 1765703 5 [(2, 1), (882851, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_882851, by reduce_mod_char; decide⟩

private theorem prime_1766137 : Nat.Prime 1766137 := by
  refine primeOfLucasCertificate 1766137 5 [(2, 3), (3, 1), (73589, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_73589, by reduce_mod_char; decide⟩

private theorem prime_1766579 : Nat.Prime 1766579 := by
  refine primeOfLucasCertificate 1766579 2 [(2, 1), (11, 1), (59, 1), (1361, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_1361, by reduce_mod_char; decide⟩

private theorem prime_1767023 : Nat.Prime 1767023 := by
  refine primeOfLucasCertificate 1767023 5 [(2, 1), (173, 1), (5107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩
  · exact ⟨prime_5107, by reduce_mod_char; decide⟩

private theorem prime_1767461 : Nat.Prime 1767461 := by
  refine primeOfLucasCertificate 1767461 2 [(2, 2), (5, 1), (67, 1), (1319, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_1319, by reduce_mod_char; decide⟩

private theorem prime_1767889 : Nat.Prime 1767889 := by
  refine primeOfLucasCertificate 1767889 11 [(2, 4), (3, 2), (12277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_12277, by reduce_mod_char; decide⟩

private theorem prime_1768321 : Nat.Prime 1768321 := by
  refine primeOfLucasCertificate 1768321 37 [(2, 7), (3, 2), (5, 1), (307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_307, by reduce_mod_char; decide⟩

private theorem prime_1768759 : Nat.Prime 1768759 := by
  refine primeOfLucasCertificate 1768759 6 [(2, 1), (3, 1), (294793, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_294793, by reduce_mod_char; decide⟩

private theorem prime_1769197 : Nat.Prime 1769197 := by
  refine primeOfLucasCertificate 1769197 5 [(2, 2), (3, 1), (11, 1), (13, 1), (1031, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1031, by reduce_mod_char; decide⟩

private theorem prime_1769639 : Nat.Prime 1769639 := by
  refine primeOfLucasCertificate 1769639 7 [(2, 1), (13, 1), (29, 1), (2347, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_2347, by reduce_mod_char; decide⟩

private theorem prime_1770077 : Nat.Prime 1770077 := by
  refine primeOfLucasCertificate 1770077 2 [(2, 2), (7, 2), (11, 1), (821, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_821, by reduce_mod_char; decide⟩

private theorem prime_1770521 : Nat.Prime 1770521 := by
  refine primeOfLucasCertificate 1770521 3 [(2, 3), (5, 1), (44263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_44263, by reduce_mod_char; decide⟩

private theorem prime_1770961 : Nat.Prime 1770961 := by
  refine primeOfLucasCertificate 1770961 14 [(2, 4), (3, 1), (5, 1), (47, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_1771397 : Nat.Prime 1771397 := by
  refine primeOfLucasCertificate 1771397 2 [(2, 2), (11, 1), (127, 1), (317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩

private theorem prime_1771799 : Nat.Prime 1771799 := by
  refine primeOfLucasCertificate 1771799 7 [(2, 1), (7, 1), (271, 1), (467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩
  · exact ⟨prime_467, by reduce_mod_char; decide⟩

private theorem prime_1772237 : Nat.Prime 1772237 := by
  refine primeOfLucasCertificate 1772237 2 [(2, 2), (443059, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_443059, by reduce_mod_char; decide⟩

private theorem prime_1772677 : Nat.Prime 1772677 := by
  refine primeOfLucasCertificate 1772677 2 [(2, 2), (3, 2), (41, 1), (1201, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_1201, by reduce_mod_char; decide⟩

private theorem prime_1773071 : Nat.Prime 1773071 := by
  refine primeOfLucasCertificate 1773071 22 [(2, 1), (5, 1), (13, 1), (23, 1), (593, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_593, by reduce_mod_char; decide⟩

private theorem prime_1773511 : Nat.Prime 1773511 := by
  refine primeOfLucasCertificate 1773511 3 [(2, 1), (3, 1), (5, 1), (31, 1), (1907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_1907, by reduce_mod_char; decide⟩

private theorem prime_1773949 : Nat.Prime 1773949 := by
  refine primeOfLucasCertificate 1773949 6 [(2, 2), (3, 1), (11, 1), (89, 1), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_1774373 : Nat.Prime 1774373 := by
  refine primeOfLucasCertificate 1774373 2 [(2, 2), (19, 1), (37, 1), (631, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_631, by reduce_mod_char; decide⟩

private theorem prime_1774813 : Nat.Prime 1774813 := by
  refine primeOfLucasCertificate 1774813 5 [(2, 2), (3, 1), (13, 1), (31, 1), (367, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_367, by reduce_mod_char; decide⟩

private theorem prime_1775243 : Nat.Prime 1775243 := by
  refine primeOfLucasCertificate 1775243 2 [(2, 1), (7, 1), (17, 1), (7459, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_7459, by reduce_mod_char; decide⟩

private theorem prime_1775687 : Nat.Prime 1775687 := by
  refine primeOfLucasCertificate 1775687 5 [(2, 1), (11, 1), (80713, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_80713, by reduce_mod_char; decide⟩

private theorem prime_1776119 : Nat.Prime 1776119 := by
  refine primeOfLucasCertificate 1776119 7 [(2, 1), (888059, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_888059, by reduce_mod_char; decide⟩

private theorem prime_1776539 : Nat.Prime 1776539 := by
  refine primeOfLucasCertificate 1776539 6 [(2, 1), (19, 1), (46751, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_46751, by reduce_mod_char; decide⟩

private theorem prime_1776967 : Nat.Prime 1776967 := by
  refine primeOfLucasCertificate 1776967 5 [(2, 1), (3, 1), (73, 1), (4057, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_4057, by reduce_mod_char; decide⟩

private theorem prime_1777411 : Nat.Prime 1777411 := by
  refine primeOfLucasCertificate 1777411 2 [(2, 1), (3, 3), (5, 1), (29, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_1777823 : Nat.Prime 1777823 := by
  refine primeOfLucasCertificate 1777823 5 [(2, 1), (47, 1), (18913, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_18913, by reduce_mod_char; decide⟩

private theorem prime_1778263 : Nat.Prime 1778263 := by
  refine primeOfLucasCertificate 1778263 3 [(2, 1), (3, 1), (296377, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_296377, by reduce_mod_char; decide⟩

private theorem prime_1778683 : Nat.Prime 1778683 := by
  refine primeOfLucasCertificate 1778683 2 [(2, 1), (3, 1), (23, 1), (12889, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_12889, by reduce_mod_char; decide⟩

private theorem prime_1779109 : Nat.Prime 1779109 := by
  refine primeOfLucasCertificate 1779109 2 [(2, 2), (3, 1), (37, 1), (4007, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_4007, by reduce_mod_char; decide⟩

private theorem prime_1779541 : Nat.Prime 1779541 := by
  refine primeOfLucasCertificate 1779541 2 [(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_1779983 : Nat.Prime 1779983 := by
  refine primeOfLucasCertificate 1779983 5 [(2, 1), (257, 1), (3463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩
  · exact ⟨prime_3463, by reduce_mod_char; decide⟩

private theorem prime_1780411 : Nat.Prime 1780411 := by
  refine primeOfLucasCertificate 1780411 3 [(2, 1), (3, 1), (5, 1), (17, 1), (3491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3491, by reduce_mod_char; decide⟩

private theorem prime_1780837 : Nat.Prime 1780837 := by
  refine primeOfLucasCertificate 1780837 2 [(2, 2), (3, 1), (148403, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_148403, by reduce_mod_char; decide⟩

private theorem prime_1781239 : Nat.Prime 1781239 := by
  refine primeOfLucasCertificate 1781239 6 [(2, 1), (3, 1), (29, 2), (353, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_353, by reduce_mod_char; decide⟩

private theorem prime_1781677 : Nat.Prime 1781677 := by
  refine primeOfLucasCertificate 1781677 11 [(2, 2), (3, 6), (13, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_1782113 : Nat.Prime 1782113 := by
  refine primeOfLucasCertificate 1782113 3 [(2, 5), (55691, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_55691, by reduce_mod_char; decide⟩

private theorem prime_1782553 : Nat.Prime 1782553 := by
  refine primeOfLucasCertificate 1782553 5 [(2, 3), (3, 1), (17, 2), (257, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩

private theorem prime_1782997 : Nat.Prime 1782997 := by
  refine primeOfLucasCertificate 1782997 5 [(2, 2), (3, 1), (31, 1), (4793, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_4793, by reduce_mod_char; decide⟩

private theorem prime_1783429 : Nat.Prime 1783429 := by
  refine primeOfLucasCertificate 1783429 6 [(2, 2), (3, 1), (331, 1), (449, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_331, by reduce_mod_char; decide⟩
  · exact ⟨prime_449, by reduce_mod_char; decide⟩

private theorem prime_1783867 : Nat.Prime 1783867 := by
  refine primeOfLucasCertificate 1783867 2 [(2, 1), (3, 1), (7, 1), (42473, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_42473, by reduce_mod_char; decide⟩

private theorem prime_1784297 : Nat.Prime 1784297 := by
  refine primeOfLucasCertificate 1784297 3 [(2, 3), (223037, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_223037, by reduce_mod_char; decide⟩

private theorem prime_1784743 : Nat.Prime 1784743 := by
  refine primeOfLucasCertificate 1784743 3 [(2, 1), (3, 1), (297457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_297457, by reduce_mod_char; decide⟩

private theorem prime_1785151 : Nat.Prime 1785151 := by
  refine primeOfLucasCertificate 1785151 3 [(2, 1), (3, 2), (5, 2), (3967, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3967, by reduce_mod_char; decide⟩

private theorem prime_1785593 : Nat.Prime 1785593 := by
  refine primeOfLucasCertificate 1785593 3 [(2, 3), (61, 1), (3659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_3659, by reduce_mod_char; decide⟩

private theorem prime_1786039 : Nat.Prime 1786039 := by
  refine primeOfLucasCertificate 1786039 15 [(2, 1), (3, 1), (19, 1), (15667, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_15667, by reduce_mod_char; decide⟩

private theorem prime_1786483 : Nat.Prime 1786483 := by
  refine primeOfLucasCertificate 1786483 2 [(2, 1), (3, 3), (33083, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_33083, by reduce_mod_char; decide⟩

private theorem prime_1786913 : Nat.Prime 1786913 := by
  refine primeOfLucasCertificate 1786913 3 [(2, 5), (19, 1), (2939, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_2939, by reduce_mod_char; decide⟩

private theorem prime_1787351 : Nat.Prime 1787351 := by
  refine primeOfLucasCertificate 1787351 13 [(2, 1), (5, 2), (35747, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_35747, by reduce_mod_char; decide⟩

private theorem prime_1787783 : Nat.Prime 1787783 := by
  refine primeOfLucasCertificate 1787783 5 [(2, 1), (173, 1), (5167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩
  · exact ⟨prime_5167, by reduce_mod_char; decide⟩

private theorem prime_1788229 : Nat.Prime 1788229 := by
  refine primeOfLucasCertificate 1788229 22 [(2, 2), (3, 2), (13, 1), (3821, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_3821, by reduce_mod_char; decide⟩

private theorem prime_1788673 : Nat.Prime 1788673 := by
  refine primeOfLucasCertificate 1788673 5 [(2, 8), (3, 1), (17, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_1789093 : Nat.Prime 1789093 := by
  refine primeOfLucasCertificate 1789093 2 [(2, 2), (3, 2), (49697, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_49697, by reduce_mod_char; decide⟩

private theorem prime_1789519 : Nat.Prime 1789519 := by
  refine primeOfLucasCertificate 1789519 3 [(2, 1), (3, 1), (101, 1), (2953, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_2953, by reduce_mod_char; decide⟩

private theorem prime_1789951 : Nat.Prime 1789951 := by
  refine primeOfLucasCertificate 1789951 3 [(2, 1), (3, 1), (5, 2), (11933, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11933, by reduce_mod_char; decide⟩

private theorem prime_1790363 : Nat.Prime 1790363 := by
  refine primeOfLucasCertificate 1790363 2 [(2, 1), (7, 2), (18269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_18269, by reduce_mod_char; decide⟩

private theorem prime_1790809 : Nat.Prime 1790809 := by
  refine primeOfLucasCertificate 1790809 13 [(2, 3), (3, 1), (29, 1), (31, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_1791247 : Nat.Prime 1791247 := by
  refine primeOfLucasCertificate 1791247 3 [(2, 1), (3, 1), (79, 1), (3779, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_3779, by reduce_mod_char; decide⟩

private theorem prime_1791689 : Nat.Prime 1791689 := by
  refine primeOfLucasCertificate 1791689 3 [(2, 3), (37, 1), (6053, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_6053, by reduce_mod_char; decide⟩

private theorem prime_1792129 : Nat.Prime 1792129 := by
  refine primeOfLucasCertificate 1792129 17 [(2, 7), (3, 1), (13, 1), (359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩

private theorem prime_1792559 : Nat.Prime 1792559 := by
  refine primeOfLucasCertificate 1792559 13 [(2, 1), (241, 1), (3719, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩
  · exact ⟨prime_3719, by reduce_mod_char; decide⟩

private theorem prime_1792991 : Nat.Prime 1792991 := by
  refine primeOfLucasCertificate 1792991 7 [(2, 1), (5, 1), (17, 1), (53, 1), (199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩

private theorem prime_1793419 : Nat.Prime 1793419 := by
  refine primeOfLucasCertificate 1793419 2 [(2, 1), (3, 1), (11, 1), (29, 1), (937, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_937, by reduce_mod_char; decide⟩

private theorem prime_1793863 : Nat.Prime 1793863 := by
  refine primeOfLucasCertificate 1793863 3 [(2, 1), (3, 2), (7, 1), (23, 1), (619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_619, by reduce_mod_char; decide⟩

private theorem prime_1794301 : Nat.Prime 1794301 := by
  refine primeOfLucasCertificate 1794301 2 [(2, 2), (3, 1), (5, 2), (5981, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5981, by reduce_mod_char; decide⟩

private theorem prime_1794733 : Nat.Prime 1794733 := by
  refine primeOfLucasCertificate 1794733 5 [(2, 2), (3, 1), (149561, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_149561, by reduce_mod_char; decide⟩

private theorem prime_1795153 : Nat.Prime 1795153 := by
  refine primeOfLucasCertificate 1795153 5 [(2, 4), (3, 1), (149, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_1795583 : Nat.Prime 1795583 := by
  refine primeOfLucasCertificate 1795583 5 [(2, 1), (31, 1), (28961, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_28961, by reduce_mod_char; decide⟩

private theorem prime_1796021 : Nat.Prime 1796021 := by
  refine primeOfLucasCertificate 1796021 2 [(2, 2), (5, 1), (89, 1), (1009, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_1009, by reduce_mod_char; decide⟩

private theorem prime_1796437 : Nat.Prime 1796437 := by
  refine primeOfLucasCertificate 1796437 5 [(2, 2), (3, 2), (139, 1), (359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩

private theorem prime_1796863 : Nat.Prime 1796863 := by
  refine primeOfLucasCertificate 1796863 3 [(2, 1), (3, 1), (299477, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_299477, by reduce_mod_char; decide⟩

private theorem prime_1797307 : Nat.Prime 1797307 := by
  refine primeOfLucasCertificate 1797307 2 [(2, 1), (3, 1), (7, 1), (42793, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_42793, by reduce_mod_char; decide⟩

private theorem prime_1797751 : Nat.Prime 1797751 := by
  refine primeOfLucasCertificate 1797751 3 [(2, 1), (3, 2), (5, 3), (17, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_1798189 : Nat.Prime 1798189 := by
  refine primeOfLucasCertificate 1798189 14 [(2, 2), (3, 1), (7, 1), (21407, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_21407, by reduce_mod_char; decide⟩

private theorem prime_1798633 : Nat.Prime 1798633 := by
  refine primeOfLucasCertificate 1798633 10 [(2, 3), (3, 3), (11, 1), (757, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_757, by reduce_mod_char; decide⟩

private theorem prime_1799081 : Nat.Prime 1799081 := by
  refine primeOfLucasCertificate 1799081 6 [(2, 3), (5, 1), (41, 1), (1097, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_1097, by reduce_mod_char; decide⟩

private theorem prime_1799527 : Nat.Prime 1799527 := by
  refine primeOfLucasCertificate 1799527 5 [(2, 1), (3, 1), (107, 1), (2803, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_2803, by reduce_mod_char; decide⟩

private theorem prime_1799969 : Nat.Prime 1799969 := by
  refine primeOfLucasCertificate 1799969 3 [(2, 5), (56249, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_56249, by reduce_mod_char; decide⟩

private theorem prime_1800413 : Nat.Prime 1800413 := by
  refine primeOfLucasCertificate 1800413 2 [(2, 2), (450103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_450103, by reduce_mod_char; decide⟩

private theorem prime_1800859 : Nat.Prime 1800859 := by
  refine primeOfLucasCertificate 1800859 2 [(2, 1), (3, 1), (19, 1), (15797, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_15797, by reduce_mod_char; decide⟩

private theorem prime_1801297 : Nat.Prime 1801297 := by
  refine primeOfLucasCertificate 1801297 5 [(2, 4), (3, 2), (7, 1), (1787, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1787, by reduce_mod_char; decide⟩

private theorem prime_1801733 : Nat.Prime 1801733 := by
  refine primeOfLucasCertificate 1801733 3 [(2, 2), (19, 1), (151, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_1802149 : Nat.Prime 1802149 := by
  refine primeOfLucasCertificate 1802149 7 [(2, 2), (3, 1), (79, 1), (1901, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_1901, by reduce_mod_char; decide⟩

private theorem prime_1802597 : Nat.Prime 1802597 := by
  refine primeOfLucasCertificate 1802597 2 [(2, 2), (450649, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_450649, by reduce_mod_char; decide⟩

private theorem prime_1803031 : Nat.Prime 1803031 := by
  refine primeOfLucasCertificate 1803031 3 [(2, 1), (3, 1), (5, 1), (60101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_60101, by reduce_mod_char; decide⟩

private theorem prime_1803469 : Nat.Prime 1803469 := by
  refine primeOfLucasCertificate 1803469 7 [(2, 2), (3, 1), (137, 1), (1097, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩
  · exact ⟨prime_1097, by reduce_mod_char; decide⟩

private theorem prime_1803889 : Nat.Prime 1803889 := by
  refine primeOfLucasCertificate 1803889 11 [(2, 4), (3, 2), (12527, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_12527, by reduce_mod_char; decide⟩

private theorem prime_1804321 : Nat.Prime 1804321 := by
  refine primeOfLucasCertificate 1804321 11 [(2, 5), (3, 2), (5, 1), (7, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_1804763 : Nat.Prime 1804763 := by
  refine primeOfLucasCertificate 1804763 2 [(2, 1), (397, 1), (2273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_397, by reduce_mod_char; decide⟩
  · exact ⟨prime_2273, by reduce_mod_char; decide⟩

private theorem prime_1805203 : Nat.Prime 1805203 := by
  refine primeOfLucasCertificate 1805203 2 [(2, 1), (3, 2), (7, 1), (14327, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_14327, by reduce_mod_char; decide⟩

private theorem prime_1805651 : Nat.Prime 1805651 := by
  refine primeOfLucasCertificate 1805651 2 [(2, 1), (5, 2), (7, 2), (11, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_1806089 : Nat.Prime 1806089 := by
  refine primeOfLucasCertificate 1806089 3 [(2, 3), (61, 1), (3701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_3701, by reduce_mod_char; decide⟩

private theorem prime_1806533 : Nat.Prime 1806533 := by
  refine primeOfLucasCertificate 1806533 2 [(2, 2), (7, 2), (13, 1), (709, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_709, by reduce_mod_char; decide⟩

private theorem prime_1806977 : Nat.Prime 1806977 := by
  refine primeOfLucasCertificate 1806977 3 [(2, 7), (19, 1), (743, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_743, by reduce_mod_char; decide⟩

private theorem prime_1807397 : Nat.Prime 1807397 := by
  refine primeOfLucasCertificate 1807397 2 [(2, 2), (29, 1), (15581, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_15581, by reduce_mod_char; decide⟩

private theorem prime_1807837 : Nat.Prime 1807837 := by
  refine primeOfLucasCertificate 1807837 7 [(2, 2), (3, 1), (79, 1), (1907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_1907, by reduce_mod_char; decide⟩

private theorem prime_1808281 : Nat.Prime 1808281 := by
  refine primeOfLucasCertificate 1808281 7 [(2, 3), (3, 2), (5, 1), (5023, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5023, by reduce_mod_char; decide⟩

private theorem prime_1808713 : Nat.Prime 1808713 := by
  refine primeOfLucasCertificate 1808713 5 [(2, 3), (3, 2), (25121, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_25121, by reduce_mod_char; decide⟩

private theorem prime_1809149 : Nat.Prime 1809149 := by
  refine primeOfLucasCertificate 1809149 2 [(2, 2), (11, 1), (41117, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_41117, by reduce_mod_char; decide⟩

private theorem prime_1809583 : Nat.Prime 1809583 := by
  refine primeOfLucasCertificate 1809583 3 [(2, 1), (3, 1), (17, 1), (113, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_1810013 : Nat.Prime 1810013 := by
  refine primeOfLucasCertificate 1810013 2 [(2, 2), (107, 1), (4229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩
  · exact ⟨prime_4229, by reduce_mod_char; decide⟩

private theorem prime_1810451 : Nat.Prime 1810451 := by
  refine primeOfLucasCertificate 1810451 2 [(2, 1), (5, 2), (36209, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_36209, by reduce_mod_char; decide⟩

private theorem prime_1810889 : Nat.Prime 1810889 := by
  refine primeOfLucasCertificate 1810889 3 [(2, 3), (41, 1), (5521, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_5521, by reduce_mod_char; decide⟩

private theorem prime_1811323 : Nat.Prime 1811323 := by
  refine primeOfLucasCertificate 1811323 5 [(2, 1), (3, 5), (3727, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_3727, by reduce_mod_char; decide⟩

private theorem prime_1811767 : Nat.Prime 1811767 := by
  refine primeOfLucasCertificate 1811767 6 [(2, 1), (3, 1), (11, 1), (97, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_1812199 : Nat.Prime 1812199 := by
  refine primeOfLucasCertificate 1812199 3 [(2, 1), (3, 1), (31, 1), (9743, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_9743, by reduce_mod_char; decide⟩

private theorem prime_1812623 : Nat.Prime 1812623 := by
  refine primeOfLucasCertificate 1812623 5 [(2, 1), (7, 1), (43, 1), (3011, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_3011, by reduce_mod_char; decide⟩

private theorem prime_1813039 : Nat.Prime 1813039 := by
  refine primeOfLucasCertificate 1813039 3 [(2, 1), (3, 1), (302173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_302173, by reduce_mod_char; decide⟩

private theorem prime_1813477 : Nat.Prime 1813477 := by
  refine primeOfLucasCertificate 1813477 6 [(2, 2), (3, 1), (7, 1), (21589, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_21589, by reduce_mod_char; decide⟩

private theorem prime_1813913 : Nat.Prime 1813913 := by
  refine primeOfLucasCertificate 1813913 3 [(2, 3), (43, 1), (5273, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_5273, by reduce_mod_char; decide⟩

private theorem prime_1814357 : Nat.Prime 1814357 := by
  refine primeOfLucasCertificate 1814357 2 [(2, 2), (29, 1), (15641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_15641, by reduce_mod_char; decide⟩

private theorem prime_1814803 : Nat.Prime 1814803 := by
  refine primeOfLucasCertificate 1814803 2 [(2, 1), (3, 1), (11, 1), (31, 1), (887, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_887, by reduce_mod_char; decide⟩

private theorem prime_1815251 : Nat.Prime 1815251 := by
  refine primeOfLucasCertificate 1815251 2 [(2, 1), (5, 3), (53, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_1815691 : Nat.Prime 1815691 := by
  refine primeOfLucasCertificate 1815691 2 [(2, 1), (3, 1), (5, 1), (29, 1), (2087, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_2087, by reduce_mod_char; decide⟩

private theorem prime_1816141 : Nat.Prime 1816141 := by
  refine primeOfLucasCertificate 1816141 2 [(2, 2), (3, 1), (5, 1), (30269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_30269, by reduce_mod_char; decide⟩

private theorem prime_1816583 : Nat.Prime 1816583 := by
  refine primeOfLucasCertificate 1816583 5 [(2, 1), (439, 1), (2069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩
  · exact ⟨prime_2069, by reduce_mod_char; decide⟩

private theorem prime_1817009 : Nat.Prime 1817009 := by
  refine primeOfLucasCertificate 1817009 3 [(2, 4), (19, 1), (43, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_1817449 : Nat.Prime 1817449 := by
  refine primeOfLucasCertificate 1817449 29 [(2, 3), (3, 1), (41, 1), (1847, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_1847, by reduce_mod_char; decide⟩

private theorem prime_1817891 : Nat.Prime 1817891 := by
  refine primeOfLucasCertificate 1817891 2 [(2, 1), (5, 1), (181789, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_181789, by reduce_mod_char; decide⟩

private theorem prime_1818331 : Nat.Prime 1818331 := by
  refine primeOfLucasCertificate 1818331 7 [(2, 1), (3, 1), (5, 1), (60611, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_60611, by reduce_mod_char; decide⟩

private theorem prime_1818781 : Nat.Prime 1818781 := by
  refine primeOfLucasCertificate 1818781 10 [(2, 2), (3, 1), (5, 1), (30313, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_30313, by reduce_mod_char; decide⟩

private theorem prime_1819217 : Nat.Prime 1819217 := by
  refine primeOfLucasCertificate 1819217 3 [(2, 4), (7, 1), (37, 1), (439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩

private theorem prime_1819667 : Nat.Prime 1819667 := by
  refine primeOfLucasCertificate 1819667 2 [(2, 1), (909833, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_909833, by reduce_mod_char; decide⟩

private theorem prime_1820111 : Nat.Prime 1820111 := by
  refine primeOfLucasCertificate 1820111 13 [(2, 1), (5, 1), (182011, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_182011, by reduce_mod_char; decide⟩

private theorem prime_1820557 : Nat.Prime 1820557 := by
  refine primeOfLucasCertificate 1820557 2 [(2, 2), (3, 5), (1873, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1873, by reduce_mod_char; decide⟩

private theorem prime_1820999 : Nat.Prime 1820999 := by
  refine primeOfLucasCertificate 1820999 11 [(2, 1), (19, 1), (173, 1), (277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩

private theorem prime_1821433 : Nat.Prime 1821433 := by
  refine primeOfLucasCertificate 1821433 10 [(2, 3), (3, 1), (29, 1), (2617, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_2617, by reduce_mod_char; decide⟩

private theorem prime_1821877 : Nat.Prime 1821877 := by
  refine primeOfLucasCertificate 1821877 5 [(2, 2), (3, 1), (7, 1), (23, 2), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_1822321 : Nat.Prime 1822321 := by
  refine primeOfLucasCertificate 1822321 11 [(2, 4), (3, 2), (5, 1), (2531, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2531, by reduce_mod_char; decide⟩

private theorem prime_1822703 : Nat.Prime 1822703 := by
  refine primeOfLucasCertificate 1822703 5 [(2, 1), (7, 3), (2657, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2657, by reduce_mod_char; decide⟩

private theorem prime_1823153 : Nat.Prime 1823153 := by
  refine primeOfLucasCertificate 1823153 3 [(2, 4), (113947, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_113947, by reduce_mod_char; decide⟩

private theorem prime_1823603 : Nat.Prime 1823603 := by
  refine primeOfLucasCertificate 1823603 2 [(2, 1), (11, 1), (82891, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_82891, by reduce_mod_char; decide⟩

private theorem prime_1824047 : Nat.Prime 1824047 := by
  refine primeOfLucasCertificate 1824047 5 [(2, 1), (7, 1), (113, 1), (1153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_1153, by reduce_mod_char; decide⟩

private theorem prime_1824481 : Nat.Prime 1824481 := by
  refine primeOfLucasCertificate 1824481 11 [(2, 5), (3, 2), (5, 1), (7, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_1824919 : Nat.Prime 1824919 := by
  refine primeOfLucasCertificate 1824919 3 [(2, 1), (3, 1), (304153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_304153, by reduce_mod_char; decide⟩

private theorem prime_1825357 : Nat.Prime 1825357 := by
  refine primeOfLucasCertificate 1825357 5 [(2, 2), (3, 1), (13, 1), (11701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_11701, by reduce_mod_char; decide⟩

private theorem prime_1825787 : Nat.Prime 1825787 := by
  refine primeOfLucasCertificate 1825787 2 [(2, 1), (19, 1), (23, 1), (2089, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_2089, by reduce_mod_char; decide⟩

private theorem prime_1826207 : Nat.Prime 1826207 := by
  refine primeOfLucasCertificate 1826207 5 [(2, 1), (913103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_913103, by reduce_mod_char; decide⟩

private theorem prime_1826651 : Nat.Prime 1826651 := by
  refine primeOfLucasCertificate 1826651 2 [(2, 1), (5, 2), (7, 1), (17, 1), (307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_307, by reduce_mod_char; decide⟩

private theorem prime_1827101 : Nat.Prime 1827101 := by
  refine primeOfLucasCertificate 1827101 7 [(2, 2), (5, 2), (11, 2), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_1827533 : Nat.Prime 1827533 := by
  refine primeOfLucasCertificate 1827533 2 [(2, 2), (7, 1), (65269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_65269, by reduce_mod_char; decide⟩

private theorem prime_1827983 : Nat.Prime 1827983 := by
  refine primeOfLucasCertificate 1827983 5 [(2, 1), (13, 1), (167, 1), (421, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩
  · exact ⟨prime_421, by reduce_mod_char; decide⟩

private theorem prime_1828433 : Nat.Prime 1828433 := by
  refine primeOfLucasCertificate 1828433 3 [(2, 4), (114277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_114277, by reduce_mod_char; decide⟩

private theorem prime_1828867 : Nat.Prime 1828867 := by
  refine primeOfLucasCertificate 1828867 5 [(2, 1), (3, 1), (13, 1), (23447, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23447, by reduce_mod_char; decide⟩

private theorem prime_1829309 : Nat.Prime 1829309 := by
  refine primeOfLucasCertificate 1829309 2 [(2, 2), (13, 1), (127, 1), (277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩

private theorem prime_1829759 : Nat.Prime 1829759 := by
  refine primeOfLucasCertificate 1829759 7 [(2, 1), (7, 2), (18671, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_18671, by reduce_mod_char; decide⟩

private theorem prime_1830181 : Nat.Prime 1830181 := by
  refine primeOfLucasCertificate 1830181 10 [(2, 2), (3, 1), (5, 1), (11, 1), (47, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1830629 : Nat.Prime 1830629 := by
  refine primeOfLucasCertificate 1830629 2 [(2, 2), (17, 1), (26921, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_26921, by reduce_mod_char; decide⟩

private theorem prime_1831079 : Nat.Prime 1831079 := by
  refine primeOfLucasCertificate 1831079 19 [(2, 1), (915539, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_915539, by reduce_mod_char; decide⟩

private theorem prime_1831523 : Nat.Prime 1831523 := by
  refine primeOfLucasCertificate 1831523 5 [(2, 1), (7, 2), (11, 1), (1699, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1699, by reduce_mod_char; decide⟩

private theorem prime_1831969 : Nat.Prime 1831969 := by
  refine primeOfLucasCertificate 1831969 7 [(2, 5), (3, 2), (6361, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_6361, by reduce_mod_char; decide⟩

private theorem prime_1832419 : Nat.Prime 1832419 := by
  refine primeOfLucasCertificate 1832419 3 [(2, 1), (3, 2), (7, 1), (14543, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_14543, by reduce_mod_char; decide⟩

private theorem prime_1832863 : Nat.Prime 1832863 := by
  refine primeOfLucasCertificate 1832863 3 [(2, 1), (3, 1), (305477, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_305477, by reduce_mod_char; decide⟩

private theorem prime_1833269 : Nat.Prime 1833269 := by
  refine primeOfLucasCertificate 1833269 2 [(2, 2), (458317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_458317, by reduce_mod_char; decide⟩

private theorem prime_1833701 : Nat.Prime 1833701 := by
  refine primeOfLucasCertificate 1833701 10 [(2, 2), (5, 2), (11, 1), (1667, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1667, by reduce_mod_char; decide⟩

private theorem prime_1834153 : Nat.Prime 1834153 := by
  refine primeOfLucasCertificate 1834153 5 [(2, 3), (3, 1), (76423, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_76423, by reduce_mod_char; decide⟩

private theorem prime_1834603 : Nat.Prime 1834603 := by
  refine primeOfLucasCertificate 1834603 3 [(2, 1), (3, 1), (7, 1), (11, 2), (19, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_1835051 : Nat.Prime 1835051 := by
  refine primeOfLucasCertificate 1835051 6 [(2, 1), (5, 2), (7, 3), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_1835501 : Nat.Prime 1835501 := by
  refine primeOfLucasCertificate 1835501 2 [(2, 2), (5, 3), (3671, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3671, by reduce_mod_char; decide⟩

private theorem prime_1835947 : Nat.Prime 1835947 := by
  refine primeOfLucasCertificate 1835947 2 [(2, 1), (3, 4), (7, 1), (1619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1619, by reduce_mod_char; decide⟩

private theorem prime_1836383 : Nat.Prime 1836383 := by
  refine primeOfLucasCertificate 1836383 5 [(2, 1), (101, 1), (9091, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_9091, by reduce_mod_char; decide⟩

private theorem prime_1836827 : Nat.Prime 1836827 := by
  refine primeOfLucasCertificate 1836827 2 [(2, 1), (23, 1), (73, 1), (547, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩
  · exact ⟨prime_547, by reduce_mod_char; decide⟩

private theorem prime_1837273 : Nat.Prime 1837273 := by
  refine primeOfLucasCertificate 1837273 5 [(2, 3), (3, 1), (37, 1), (2069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_2069, by reduce_mod_char; decide⟩

private theorem prime_1837709 : Nat.Prime 1837709 := by
  refine primeOfLucasCertificate 1837709 2 [(2, 2), (459427, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_459427, by reduce_mod_char; decide⟩

private theorem prime_1838143 : Nat.Prime 1838143 := by
  refine primeOfLucasCertificate 1838143 5 [(2, 1), (3, 2), (17, 1), (6007, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_6007, by reduce_mod_char; decide⟩

private theorem prime_1838591 : Nat.Prime 1838591 := by
  refine primeOfLucasCertificate 1838591 17 [(2, 1), (5, 1), (13, 1), (14143, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_14143, by reduce_mod_char; decide⟩

private theorem prime_1839001 : Nat.Prime 1839001 := by
  refine primeOfLucasCertificate 1839001 13 [(2, 3), (3, 1), (5, 3), (613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_613, by reduce_mod_char; decide⟩

private theorem prime_1839449 : Nat.Prime 1839449 := by
  refine primeOfLucasCertificate 1839449 3 [(2, 3), (13, 1), (23, 1), (769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_769, by reduce_mod_char; decide⟩

private theorem prime_1839857 : Nat.Prime 1839857 := by
  refine primeOfLucasCertificate 1839857 3 [(2, 4), (59, 1), (1949, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_1949, by reduce_mod_char; decide⟩

private theorem prime_1840297 : Nat.Prime 1840297 := by
  refine primeOfLucasCertificate 1840297 11 [(2, 3), (3, 1), (76679, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_76679, by reduce_mod_char; decide⟩

private theorem prime_1840747 : Nat.Prime 1840747 := by
  refine primeOfLucasCertificate 1840747 2 [(2, 1), (3, 1), (29, 1), (71, 1), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_1841171 : Nat.Prime 1841171 := by
  refine primeOfLucasCertificate 1841171 6 [(2, 1), (5, 1), (184117, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_184117, by reduce_mod_char; decide⟩

private theorem prime_1841621 : Nat.Prime 1841621 := by
  refine primeOfLucasCertificate 1841621 3 [(2, 2), (5, 1), (11, 2), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_1842073 : Nat.Prime 1842073 := by
  refine primeOfLucasCertificate 1842073 10 [(2, 3), (3, 1), (76753, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_76753, by reduce_mod_char; decide⟩

private theorem prime_1842523 : Nat.Prime 1842523 := by
  refine primeOfLucasCertificate 1842523 2 [(2, 1), (3, 1), (11, 1), (27917, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_27917, by reduce_mod_char; decide⟩

private theorem prime_1842961 : Nat.Prime 1842961 := by
  refine primeOfLucasCertificate 1842961 19 [(2, 4), (3, 1), (5, 1), (7, 1), (1097, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1097, by reduce_mod_char; decide⟩

private theorem prime_1843357 : Nat.Prime 1843357 := by
  refine primeOfLucasCertificate 1843357 2 [(2, 2), (3, 1), (29, 1), (5297, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_5297, by reduce_mod_char; decide⟩

private theorem prime_1843801 : Nat.Prime 1843801 := by
  refine primeOfLucasCertificate 1843801 13 [(2, 3), (3, 1), (5, 2), (7, 1), (439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩

private theorem prime_1844243 : Nat.Prime 1844243 := by
  refine primeOfLucasCertificate 1844243 2 [(2, 1), (67, 1), (13763, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_13763, by reduce_mod_char; decide⟩

private theorem prime_1844683 : Nat.Prime 1844683 := by
  refine primeOfLucasCertificate 1844683 2 [(2, 1), (3, 1), (7, 1), (167, 1), (263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩

private theorem prime_1845133 : Nat.Prime 1845133 := by
  refine primeOfLucasCertificate 1845133 2 [(2, 2), (3, 1), (179, 1), (859, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩
  · exact ⟨prime_859, by reduce_mod_char; decide⟩

private theorem prime_1845583 : Nat.Prime 1845583 := by
  refine primeOfLucasCertificate 1845583 5 [(2, 1), (3, 1), (67, 1), (4591, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_4591, by reduce_mod_char; decide⟩

private theorem prime_1846001 : Nat.Prime 1846001 := by
  refine primeOfLucasCertificate 1846001 3 [(2, 4), (5, 3), (13, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_1846441 : Nat.Prime 1846441 := by
  refine primeOfLucasCertificate 1846441 29 [(2, 3), (3, 2), (5, 1), (23, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_1846879 : Nat.Prime 1846879 := by
  refine primeOfLucasCertificate 1846879 11 [(2, 1), (3, 1), (11, 1), (27983, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_27983, by reduce_mod_char; decide⟩

private theorem prime_1847327 : Nat.Prime 1847327 := by
  refine primeOfLucasCertificate 1847327 10 [(2, 1), (13, 1), (227, 1), (313, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩
  · exact ⟨prime_313, by reduce_mod_char; decide⟩

private theorem prime_1847779 : Nat.Prime 1847779 := by
  refine primeOfLucasCertificate 1847779 2 [(2, 1), (3, 1), (223, 1), (1381, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩
  · exact ⟨prime_1381, by reduce_mod_char; decide⟩

private theorem prime_1848233 : Nat.Prime 1848233 := by
  refine primeOfLucasCertificate 1848233 3 [(2, 3), (103, 1), (2243, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_2243, by reduce_mod_char; decide⟩

private theorem prime_1848677 : Nat.Prime 1848677 := by
  refine primeOfLucasCertificate 1848677 2 [(2, 2), (601, 1), (769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_601, by reduce_mod_char; decide⟩
  · exact ⟨prime_769, by reduce_mod_char; decide⟩

private theorem prime_1849109 : Nat.Prime 1849109 := by
  refine primeOfLucasCertificate 1849109 2 [(2, 2), (23, 1), (101, 1), (199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩

private theorem prime_1849513 : Nat.Prime 1849513 := by
  refine primeOfLucasCertificate 1849513 5 [(2, 3), (3, 1), (7, 1), (101, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_1849933 : Nat.Prime 1849933 := by
  refine primeOfLucasCertificate 1849933 6 [(2, 2), (3, 3), (7, 1), (2447, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2447, by reduce_mod_char; decide⟩

private theorem prime_1850369 : Nat.Prime 1850369 := by
  refine primeOfLucasCertificate 1850369 3 [(2, 10), (13, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_1850803 : Nat.Prime 1850803 := by
  refine primeOfLucasCertificate 1850803 2 [(2, 1), (3, 1), (308467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_308467, by reduce_mod_char; decide⟩

private theorem prime_1851253 : Nat.Prime 1851253 := by
  refine primeOfLucasCertificate 1851253 6 [(2, 2), (3, 1), (13, 1), (11867, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_11867, by reduce_mod_char; decide⟩

private theorem prime_1851701 : Nat.Prime 1851701 := by
  refine primeOfLucasCertificate 1851701 3 [(2, 2), (5, 2), (18517, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_18517, by reduce_mod_char; decide⟩

private theorem prime_1852153 : Nat.Prime 1852153 := by
  refine primeOfLucasCertificate 1852153 5 [(2, 3), (3, 1), (229, 1), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_1852601 : Nat.Prime 1852601 := by
  refine primeOfLucasCertificate 1852601 3 [(2, 3), (5, 2), (59, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_1853053 : Nat.Prime 1853053 := by
  refine primeOfLucasCertificate 1853053 5 [(2, 2), (3, 1), (307, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_307, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_1853503 : Nat.Prime 1853503 := by
  refine primeOfLucasCertificate 1853503 3 [(2, 1), (3, 1), (7, 1), (44131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_44131, by reduce_mod_char; decide⟩

private theorem prime_1853947 : Nat.Prime 1853947 := by
  refine primeOfLucasCertificate 1853947 3 [(2, 1), (3, 2), (127, 1), (811, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_127, by reduce_mod_char; decide⟩
  · exact ⟨prime_811, by reduce_mod_char; decide⟩

private theorem prime_1854383 : Nat.Prime 1854383 := by
  refine primeOfLucasCertificate 1854383 5 [(2, 1), (927191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_927191, by reduce_mod_char; decide⟩

private theorem prime_1854833 : Nat.Prime 1854833 := by
  refine primeOfLucasCertificate 1854833 3 [(2, 4), (7, 1), (16561, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_16561, by reduce_mod_char; decide⟩

private theorem prime_1855279 : Nat.Prime 1855279 := by
  refine primeOfLucasCertificate 1855279 15 [(2, 1), (3, 3), (17, 1), (43, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_1855729 : Nat.Prime 1855729 := by
  refine primeOfLucasCertificate 1855729 11 [(2, 4), (3, 2), (7, 2), (263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩

private theorem prime_1856159 : Nat.Prime 1856159 := by
  refine primeOfLucasCertificate 1856159 7 [(2, 1), (928079, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_928079, by reduce_mod_char; decide⟩

private theorem prime_1856599 : Nat.Prime 1856599 := by
  refine primeOfLucasCertificate 1856599 15 [(2, 1), (3, 1), (309433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_309433, by reduce_mod_char; decide⟩

private theorem prime_1857049 : Nat.Prime 1857049 := by
  refine primeOfLucasCertificate 1857049 7 [(2, 3), (3, 1), (77377, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_77377, by reduce_mod_char; decide⟩

private theorem prime_1857481 : Nat.Prime 1857481 := by
  refine primeOfLucasCertificate 1857481 7 [(2, 3), (3, 1), (5, 1), (23, 1), (673, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_673, by reduce_mod_char; decide⟩

private theorem prime_1857931 : Nat.Prime 1857931 := by
  refine primeOfLucasCertificate 1857931 2 [(2, 1), (3, 1), (5, 1), (17, 1), (3643, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3643, by reduce_mod_char; decide⟩

private theorem prime_1858369 : Nat.Prime 1858369 := by
  refine primeOfLucasCertificate 1858369 11 [(2, 6), (3, 1), (9679, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_9679, by reduce_mod_char; decide⟩

private theorem prime_1858823 : Nat.Prime 1858823 := by
  refine primeOfLucasCertificate 1858823 5 [(2, 1), (7, 1), (31, 1), (4283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_4283, by reduce_mod_char; decide⟩

private theorem prime_1859269 : Nat.Prime 1859269 := by
  refine primeOfLucasCertificate 1859269 2 [(2, 2), (3, 1), (41, 1), (3779, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_3779, by reduce_mod_char; decide⟩

private theorem prime_1859699 : Nat.Prime 1859699 := by
  refine primeOfLucasCertificate 1859699 6 [(2, 1), (17, 1), (83, 1), (659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_659, by reduce_mod_char; decide⟩

private theorem prime_1860143 : Nat.Prime 1860143 := by
  refine primeOfLucasCertificate 1860143 5 [(2, 1), (930071, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_930071, by reduce_mod_char; decide⟩

private theorem prime_1860583 : Nat.Prime 1860583 := by
  refine primeOfLucasCertificate 1860583 5 [(2, 1), (3, 1), (17, 2), (29, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_1861033 : Nat.Prime 1861033 := by
  refine primeOfLucasCertificate 1861033 5 [(2, 3), (3, 1), (77543, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_77543, by reduce_mod_char; decide⟩

private theorem prime_1861471 : Nat.Prime 1861471 := by
  refine primeOfLucasCertificate 1861471 12 [(2, 1), (3, 2), (5, 1), (13, 1), (37, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_1861921 : Nat.Prime 1861921 := by
  refine primeOfLucasCertificate 1861921 7 [(2, 5), (3, 3), (5, 1), (431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩

private theorem prime_1862359 : Nat.Prime 1862359 := by
  refine primeOfLucasCertificate 1862359 3 [(2, 1), (3, 1), (37, 1), (8389, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_8389, by reduce_mod_char; decide⟩

private theorem prime_1862797 : Nat.Prime 1862797 := by
  refine primeOfLucasCertificate 1862797 5 [(2, 2), (3, 1), (13, 1), (11941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_11941, by reduce_mod_char; decide⟩

private theorem prime_1863247 : Nat.Prime 1863247 := by
  refine primeOfLucasCertificate 1863247 29 [(2, 1), (3, 1), (7, 1), (11, 1), (37, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_1863683 : Nat.Prime 1863683 := by
  refine primeOfLucasCertificate 1863683 2 [(2, 1), (83, 1), (103, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_1864117 : Nat.Prime 1864117 := by
  refine primeOfLucasCertificate 1864117 2 [(2, 2), (3, 2), (53, 1), (977, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_977, by reduce_mod_char; decide⟩

private theorem prime_1864571 : Nat.Prime 1864571 := by
  refine primeOfLucasCertificate 1864571 2 [(2, 1), (5, 1), (137, 1), (1361, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩
  · exact ⟨prime_1361, by reduce_mod_char; decide⟩

private theorem prime_1865027 : Nat.Prime 1865027 := by
  refine primeOfLucasCertificate 1865027 2 [(2, 1), (932513, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_932513, by reduce_mod_char; decide⟩

private theorem prime_1865471 : Nat.Prime 1865471 := by
  refine primeOfLucasCertificate 1865471 11 [(2, 1), (5, 1), (101, 1), (1847, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_1847, by reduce_mod_char; decide⟩

private theorem prime_1865917 : Nat.Prime 1865917 := by
  refine primeOfLucasCertificate 1865917 2 [(2, 2), (3, 4), (13, 1), (443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_443, by reduce_mod_char; decide⟩

private theorem prime_1866373 : Nat.Prime 1866373 := by
  refine primeOfLucasCertificate 1866373 5 [(2, 2), (3, 1), (43, 1), (3617, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_3617, by reduce_mod_char; decide⟩

private theorem prime_1866827 : Nat.Prime 1866827 := by
  refine primeOfLucasCertificate 1866827 5 [(2, 1), (13, 1), (19, 1), (3779, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_3779, by reduce_mod_char; decide⟩

private theorem prime_1867259 : Nat.Prime 1867259 := by
  refine primeOfLucasCertificate 1867259 2 [(2, 1), (499, 1), (1871, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_499, by reduce_mod_char; decide⟩
  · exact ⟨prime_1871, by reduce_mod_char; decide⟩

private theorem prime_1867711 : Nat.Prime 1867711 := by
  refine primeOfLucasCertificate 1867711 3 [(2, 1), (3, 1), (5, 1), (13, 1), (4789, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_4789, by reduce_mod_char; decide⟩

private theorem prime_1868159 : Nat.Prime 1868159 := by
  refine primeOfLucasCertificate 1868159 13 [(2, 1), (934079, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_934079, by reduce_mod_char; decide⟩

private theorem prime_1868599 : Nat.Prime 1868599 := by
  refine primeOfLucasCertificate 1868599 3 [(2, 1), (3, 2), (103811, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103811, by reduce_mod_char; decide⟩

private theorem prime_1869053 : Nat.Prime 1869053 := by
  refine primeOfLucasCertificate 1869053 2 [(2, 2), (31, 1), (15073, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_15073, by reduce_mod_char; decide⟩

private theorem prime_1869487 : Nat.Prime 1869487 := by
  refine primeOfLucasCertificate 1869487 5 [(2, 1), (3, 1), (19, 1), (23, 2), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1869929 : Nat.Prime 1869929 := by
  refine primeOfLucasCertificate 1869929 3 [(2, 3), (41, 1), (5701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_5701, by reduce_mod_char; decide⟩

private theorem prime_1870381 : Nat.Prime 1870381 := by
  refine primeOfLucasCertificate 1870381 2 [(2, 2), (3, 2), (5, 1), (10391, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_10391, by reduce_mod_char; decide⟩

private theorem prime_1870829 : Nat.Prime 1870829 := by
  refine primeOfLucasCertificate 1870829 2 [(2, 2), (113, 1), (4139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_4139, by reduce_mod_char; decide⟩

private theorem prime_1871279 : Nat.Prime 1871279 := by
  refine primeOfLucasCertificate 1871279 7 [(2, 1), (935639, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_935639, by reduce_mod_char; decide⟩

private theorem prime_1871713 : Nat.Prime 1871713 := by
  refine primeOfLucasCertificate 1871713 5 [(2, 5), (3, 2), (67, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_1872149 : Nat.Prime 1872149 := by
  refine primeOfLucasCertificate 1872149 2 [(2, 2), (83, 1), (5639, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_5639, by reduce_mod_char; decide⟩

private theorem prime_1872589 : Nat.Prime 1872589 := by
  refine primeOfLucasCertificate 1872589 2 [(2, 2), (3, 1), (29, 1), (5381, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_5381, by reduce_mod_char; decide⟩

private theorem prime_1873031 : Nat.Prime 1873031 := by
  refine primeOfLucasCertificate 1873031 17 [(2, 1), (5, 1), (187303, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_187303, by reduce_mod_char; decide⟩

private theorem prime_1873471 : Nat.Prime 1873471 := by
  refine primeOfLucasCertificate 1873471 3 [(2, 1), (3, 1), (5, 1), (197, 1), (317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩

private theorem prime_1873889 : Nat.Prime 1873889 := by
  refine primeOfLucasCertificate 1873889 3 [(2, 5), (31, 1), (1889, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_1889, by reduce_mod_char; decide⟩

private theorem prime_1874317 : Nat.Prime 1874317 := by
  refine primeOfLucasCertificate 1874317 2 [(2, 2), (3, 1), (23, 1), (6791, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_6791, by reduce_mod_char; decide⟩

private theorem prime_1874767 : Nat.Prime 1874767 := by
  refine primeOfLucasCertificate 1874767 3 [(2, 1), (3, 1), (41, 1), (7621, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_7621, by reduce_mod_char; decide⟩

private theorem prime_1875191 : Nat.Prime 1875191 := by
  refine primeOfLucasCertificate 1875191 13 [(2, 1), (5, 1), (23, 1), (31, 1), (263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩

private theorem prime_1875619 : Nat.Prime 1875619 := by
  refine primeOfLucasCertificate 1875619 2 [(2, 1), (3, 2), (79, 1), (1319, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_1319, by reduce_mod_char; decide⟩

private theorem prime_1876073 : Nat.Prime 1876073 := by
  refine primeOfLucasCertificate 1876073 3 [(2, 3), (11, 1), (21319, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_21319, by reduce_mod_char; decide⟩

private theorem prime_1876519 : Nat.Prime 1876519 := by
  refine primeOfLucasCertificate 1876519 3 [(2, 1), (3, 2), (7, 1), (53, 1), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_1876951 : Nat.Prime 1876951 := by
  refine primeOfLucasCertificate 1876951 3 [(2, 1), (3, 2), (5, 2), (43, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_1877401 : Nat.Prime 1877401 := by
  refine primeOfLucasCertificate 1877401 13 [(2, 3), (3, 2), (5, 2), (7, 1), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_1877857 : Nat.Prime 1877857 := by
  refine primeOfLucasCertificate 1877857 10 [(2, 5), (3, 1), (31, 1), (631, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_631, by reduce_mod_char; decide⟩

private theorem prime_1878299 : Nat.Prime 1878299 := by
  refine primeOfLucasCertificate 1878299 2 [(2, 1), (431, 1), (2179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩
  · exact ⟨prime_2179, by reduce_mod_char; decide⟩

private theorem prime_1878733 : Nat.Prime 1878733 := by
  refine primeOfLucasCertificate 1878733 2 [(2, 2), (3, 2), (23, 1), (2269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_2269, by reduce_mod_char; decide⟩

private theorem prime_1879187 : Nat.Prime 1879187 := by
  refine primeOfLucasCertificate 1879187 2 [(2, 1), (43, 1), (21851, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_21851, by reduce_mod_char; decide⟩

private theorem prime_1879643 : Nat.Prime 1879643 := by
  refine primeOfLucasCertificate 1879643 2 [(2, 1), (113, 1), (8317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_8317, by reduce_mod_char; decide⟩

private theorem prime_1880093 : Nat.Prime 1880093 := by
  refine primeOfLucasCertificate 1880093 2 [(2, 2), (443, 1), (1061, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_443, by reduce_mod_char; decide⟩
  · exact ⟨prime_1061, by reduce_mod_char; decide⟩

private theorem prime_1880551 : Nat.Prime 1880551 := by
  refine primeOfLucasCertificate 1880551 3 [(2, 1), (3, 3), (5, 2), (7, 1), (199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩

private theorem prime_1880993 : Nat.Prime 1880993 := by
  refine primeOfLucasCertificate 1880993 3 [(2, 5), (43, 1), (1367, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_1367, by reduce_mod_char; decide⟩

private theorem prime_1881431 : Nat.Prime 1881431 := by
  refine primeOfLucasCertificate 1881431 13 [(2, 1), (5, 1), (188143, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_188143, by reduce_mod_char; decide⟩

private theorem prime_1881889 : Nat.Prime 1881889 := by
  refine primeOfLucasCertificate 1881889 17 [(2, 5), (3, 1), (19603, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19603, by reduce_mod_char; decide⟩

private theorem prime_1882327 : Nat.Prime 1882327 := by
  refine primeOfLucasCertificate 1882327 3 [(2, 1), (3, 1), (313721, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_313721, by reduce_mod_char; decide⟩

private theorem prime_1882781 : Nat.Prime 1882781 := by
  refine primeOfLucasCertificate 1882781 2 [(2, 2), (5, 1), (23, 1), (4093, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_4093, by reduce_mod_char; decide⟩

private theorem prime_1883237 : Nat.Prime 1883237 := by
  refine primeOfLucasCertificate 1883237 2 [(2, 2), (67, 1), (7027, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_7027, by reduce_mod_char; decide⟩

private theorem prime_1883689 : Nat.Prime 1883689 := by
  refine primeOfLucasCertificate 1883689 7 [(2, 3), (3, 1), (78487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_78487, by reduce_mod_char; decide⟩

private theorem prime_1884133 : Nat.Prime 1884133 := by
  refine primeOfLucasCertificate 1884133 2 [(2, 2), (3, 2), (199, 1), (263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩

private theorem prime_1884587 : Nat.Prime 1884587 := by
  refine primeOfLucasCertificate 1884587 2 [(2, 1), (11, 1), (17, 1), (5039, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_5039, by reduce_mod_char; decide⟩

theorem gapBatch042 : ∀ x : ℕ, 1758802 ≤ x → x ≤ 1779553 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1758802 1779553 [
    (⟨1758797, prime_1758797⟩, 1759239), (⟨1759231, prime_1759231⟩, 1759673), (⟨1759673, prime_1759673⟩, 1760115),
    (⟨1760113, prime_1760113⟩, 1760555), (⟨1760533, prime_1760533⟩, 1760975), (⟨1760959, prime_1760959⟩, 1761401),
    (⟨1761379, prime_1761379⟩, 1761821), (⟨1761821, prime_1761821⟩, 1762263), (⟨1762261, prime_1762261⟩, 1762703),
    (⟨1762693, prime_1762693⟩, 1763135), (⟨1763131, prime_1763131⟩, 1763573), (⟨1763551, prime_1763551⟩, 1763993),
    (⟨1763981, prime_1763981⟩, 1764423), (⟨1764407, prime_1764407⟩, 1764849), (⟨1764839, prime_1764839⟩, 1765281),
    (⟨1765277, prime_1765277⟩, 1765719), (⟨1765703, prime_1765703⟩, 1766145), (⟨1766137, prime_1766137⟩, 1766579),
    (⟨1766579, prime_1766579⟩, 1767022), (⟨1767023, prime_1767023⟩, 1767466), (⟨1767461, prime_1767461⟩, 1767904),
    (⟨1767889, prime_1767889⟩, 1768332), (⟨1768321, prime_1768321⟩, 1768764), (⟨1768759, prime_1768759⟩, 1769202),
    (⟨1769197, prime_1769197⟩, 1769640), (⟨1769639, prime_1769639⟩, 1770082), (⟨1770077, prime_1770077⟩, 1770520),
    (⟨1770521, prime_1770521⟩, 1770964), (⟨1770961, prime_1770961⟩, 1771404), (⟨1771397, prime_1771397⟩, 1771840),
    (⟨1771799, prime_1771799⟩, 1772242), (⟨1772237, prime_1772237⟩, 1772680), (⟨1772677, prime_1772677⟩, 1773120),
    (⟨1773071, prime_1773071⟩, 1773514), (⟨1773511, prime_1773511⟩, 1773954), (⟨1773949, prime_1773949⟩, 1774392),
    (⟨1774373, prime_1774373⟩, 1774817), (⟨1774813, prime_1774813⟩, 1775257), (⟨1775243, prime_1775243⟩, 1775687),
    (⟨1775687, prime_1775687⟩, 1776131), (⟨1776119, prime_1776119⟩, 1776563), (⟨1776539, prime_1776539⟩, 1776983),
    (⟨1776967, prime_1776967⟩, 1777411), (⟨1777411, prime_1777411⟩, 1777855), (⟨1777823, prime_1777823⟩, 1778267),
    (⟨1778263, prime_1778263⟩, 1778707), (⟨1778683, prime_1778683⟩, 1779127), (⟨1779109, prime_1779109⟩, 1779553)] (by decide +kernel)

theorem gapBatch043 : ∀ x : ℕ, 1779554 ≤ x → x ≤ 1800416 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1779554 1800416 [
    (⟨1779541, prime_1779541⟩, 1779985), (⟨1779983, prime_1779983⟩, 1780427), (⟨1780411, prime_1780411⟩, 1780855),
    (⟨1780837, prime_1780837⟩, 1781281), (⟨1781239, prime_1781239⟩, 1781683), (⟨1781677, prime_1781677⟩, 1782121),
    (⟨1782113, prime_1782113⟩, 1782557), (⟨1782553, prime_1782553⟩, 1782998), (⟨1782997, prime_1782997⟩, 1783442),
    (⟨1783429, prime_1783429⟩, 1783874), (⟨1783867, prime_1783867⟩, 1784312), (⟨1784297, prime_1784297⟩, 1784742),
    (⟨1784743, prime_1784743⟩, 1785188), (⟨1785151, prime_1785151⟩, 1785596), (⟨1785593, prime_1785593⟩, 1786038),
    (⟨1786039, prime_1786039⟩, 1786484), (⟨1786483, prime_1786483⟩, 1786928), (⟨1786913, prime_1786913⟩, 1787358),
    (⟨1787351, prime_1787351⟩, 1787796), (⟨1787783, prime_1787783⟩, 1788228), (⟨1788229, prime_1788229⟩, 1788674),
    (⟨1788673, prime_1788673⟩, 1789118), (⟨1789093, prime_1789093⟩, 1789538), (⟨1789519, prime_1789519⟩, 1789964),
    (⟨1789951, prime_1789951⟩, 1790396), (⟨1790363, prime_1790363⟩, 1790809), (⟨1790809, prime_1790809⟩, 1791255),
    (⟨1791247, prime_1791247⟩, 1791693), (⟨1791689, prime_1791689⟩, 1792135), (⟨1792129, prime_1792129⟩, 1792575),
    (⟨1792559, prime_1792559⟩, 1793005), (⟨1792991, prime_1792991⟩, 1793437), (⟨1793419, prime_1793419⟩, 1793865),
    (⟨1793863, prime_1793863⟩, 1794309), (⟨1794301, prime_1794301⟩, 1794747), (⟨1794733, prime_1794733⟩, 1795179),
    (⟨1795153, prime_1795153⟩, 1795599), (⟨1795583, prime_1795583⟩, 1796029), (⟨1796021, prime_1796021⟩, 1796467),
    (⟨1796437, prime_1796437⟩, 1796883), (⟨1796863, prime_1796863⟩, 1797309), (⟨1797307, prime_1797307⟩, 1797753),
    (⟨1797751, prime_1797751⟩, 1798197), (⟨1798189, prime_1798189⟩, 1798635), (⟨1798633, prime_1798633⟩, 1799080),
    (⟨1799081, prime_1799081⟩, 1799528), (⟨1799527, prime_1799527⟩, 1799974), (⟨1799969, prime_1799969⟩, 1800416)] (by decide +kernel)

theorem gapBatch044 : ∀ x : ℕ, 1800417 ≤ x → x ≤ 1821448 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1800417 1821448 [
    (⟨1800413, prime_1800413⟩, 1800860), (⟨1800859, prime_1800859⟩, 1801306), (⟨1801297, prime_1801297⟩, 1801744),
    (⟨1801733, prime_1801733⟩, 1802180), (⟨1802149, prime_1802149⟩, 1802596), (⟨1802597, prime_1802597⟩, 1803044),
    (⟨1803031, prime_1803031⟩, 1803478), (⟨1803469, prime_1803469⟩, 1803916), (⟨1803889, prime_1803889⟩, 1804336),
    (⟨1804321, prime_1804321⟩, 1804768), (⟨1804763, prime_1804763⟩, 1805210), (⟨1805203, prime_1805203⟩, 1805650),
    (⟨1805651, prime_1805651⟩, 1806098), (⟨1806089, prime_1806089⟩, 1806536), (⟨1806533, prime_1806533⟩, 1806981),
    (⟨1806977, prime_1806977⟩, 1807425), (⟨1807397, prime_1807397⟩, 1807845), (⟨1807837, prime_1807837⟩, 1808285),
    (⟨1808281, prime_1808281⟩, 1808729), (⟨1808713, prime_1808713⟩, 1809161), (⟨1809149, prime_1809149⟩, 1809597),
    (⟨1809583, prime_1809583⟩, 1810031), (⟨1810013, prime_1810013⟩, 1810461), (⟨1810451, prime_1810451⟩, 1810899),
    (⟨1810889, prime_1810889⟩, 1811337), (⟨1811323, prime_1811323⟩, 1811771), (⟨1811767, prime_1811767⟩, 1812215),
    (⟨1812199, prime_1812199⟩, 1812647), (⟨1812623, prime_1812623⟩, 1813071), (⟨1813039, prime_1813039⟩, 1813487),
    (⟨1813477, prime_1813477⟩, 1813925), (⟨1813913, prime_1813913⟩, 1814361), (⟨1814357, prime_1814357⟩, 1814805),
    (⟨1814803, prime_1814803⟩, 1815252), (⟨1815251, prime_1815251⟩, 1815700), (⟨1815691, prime_1815691⟩, 1816140),
    (⟨1816141, prime_1816141⟩, 1816590), (⟨1816583, prime_1816583⟩, 1817032), (⟨1817009, prime_1817009⟩, 1817458),
    (⟨1817449, prime_1817449⟩, 1817898), (⟨1817891, prime_1817891⟩, 1818340), (⟨1818331, prime_1818331⟩, 1818780),
    (⟨1818781, prime_1818781⟩, 1819230), (⟨1819217, prime_1819217⟩, 1819666), (⟨1819667, prime_1819667⟩, 1820116),
    (⟨1820111, prime_1820111⟩, 1820560), (⟨1820557, prime_1820557⟩, 1821006), (⟨1820999, prime_1820999⟩, 1821448)] (by decide +kernel)

theorem gapBatch045 : ∀ x : ℕ, 1821449 ≤ x → x ≤ 1842525 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1821449 1842525 [
    (⟨1821433, prime_1821433⟩, 1821882), (⟨1821877, prime_1821877⟩, 1822326), (⟨1822321, prime_1822321⟩, 1822770),
    (⟨1822703, prime_1822703⟩, 1823153), (⟨1823153, prime_1823153⟩, 1823603), (⟨1823603, prime_1823603⟩, 1824053),
    (⟨1824047, prime_1824047⟩, 1824497), (⟨1824481, prime_1824481⟩, 1824931), (⟨1824919, prime_1824919⟩, 1825369),
    (⟨1825357, prime_1825357⟩, 1825807), (⟨1825787, prime_1825787⟩, 1826237), (⟨1826207, prime_1826207⟩, 1826657),
    (⟨1826651, prime_1826651⟩, 1827101), (⟨1827101, prime_1827101⟩, 1827551), (⟨1827533, prime_1827533⟩, 1827983),
    (⟨1827983, prime_1827983⟩, 1828433), (⟨1828433, prime_1828433⟩, 1828883), (⟨1828867, prime_1828867⟩, 1829317),
    (⟨1829309, prime_1829309⟩, 1829759), (⟨1829759, prime_1829759⟩, 1830209), (⟨1830181, prime_1830181⟩, 1830631),
    (⟨1830629, prime_1830629⟩, 1831080), (⟨1831079, prime_1831079⟩, 1831530), (⟨1831523, prime_1831523⟩, 1831974),
    (⟨1831969, prime_1831969⟩, 1832420), (⟨1832419, prime_1832419⟩, 1832870), (⟨1832863, prime_1832863⟩, 1833314),
    (⟨1833269, prime_1833269⟩, 1833720), (⟨1833701, prime_1833701⟩, 1834152), (⟨1834153, prime_1834153⟩, 1834604),
    (⟨1834603, prime_1834603⟩, 1835054), (⟨1835051, prime_1835051⟩, 1835502), (⟨1835501, prime_1835501⟩, 1835952),
    (⟨1835947, prime_1835947⟩, 1836398), (⟨1836383, prime_1836383⟩, 1836834), (⟨1836827, prime_1836827⟩, 1837278),
    (⟨1837273, prime_1837273⟩, 1837724), (⟨1837709, prime_1837709⟩, 1838160), (⟨1838143, prime_1838143⟩, 1838594),
    (⟨1838591, prime_1838591⟩, 1839042), (⟨1839001, prime_1839001⟩, 1839453), (⟨1839449, prime_1839449⟩, 1839901),
    (⟨1839857, prime_1839857⟩, 1840309), (⟨1840297, prime_1840297⟩, 1840749), (⟨1840747, prime_1840747⟩, 1841199),
    (⟨1841171, prime_1841171⟩, 1841623), (⟨1841621, prime_1841621⟩, 1842073), (⟨1842073, prime_1842073⟩, 1842525)] (by decide +kernel)

theorem gapBatch046 : ∀ x : ℕ, 1842526 ≤ x → x ≤ 1863702 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1842526 1863702 [
    (⟨1842523, prime_1842523⟩, 1842975), (⟨1842961, prime_1842961⟩, 1843413), (⟨1843357, prime_1843357⟩, 1843809),
    (⟨1843801, prime_1843801⟩, 1844253), (⟨1844243, prime_1844243⟩, 1844695), (⟨1844683, prime_1844683⟩, 1845135),
    (⟨1845133, prime_1845133⟩, 1845585), (⟨1845583, prime_1845583⟩, 1846035), (⟨1846001, prime_1846001⟩, 1846453),
    (⟨1846441, prime_1846441⟩, 1846893), (⟨1846879, prime_1846879⟩, 1847331), (⟨1847327, prime_1847327⟩, 1847780),
    (⟨1847779, prime_1847779⟩, 1848232), (⟨1848233, prime_1848233⟩, 1848686), (⟨1848677, prime_1848677⟩, 1849130),
    (⟨1849109, prime_1849109⟩, 1849562), (⟨1849513, prime_1849513⟩, 1849966), (⟨1849933, prime_1849933⟩, 1850386),
    (⟨1850369, prime_1850369⟩, 1850822), (⟨1850803, prime_1850803⟩, 1851256), (⟨1851253, prime_1851253⟩, 1851706),
    (⟨1851701, prime_1851701⟩, 1852154), (⟨1852153, prime_1852153⟩, 1852606), (⟨1852601, prime_1852601⟩, 1853054),
    (⟨1853053, prime_1853053⟩, 1853506), (⟨1853503, prime_1853503⟩, 1853956), (⟨1853947, prime_1853947⟩, 1854400),
    (⟨1854383, prime_1854383⟩, 1854836), (⟨1854833, prime_1854833⟩, 1855286), (⟨1855279, prime_1855279⟩, 1855733),
    (⟨1855729, prime_1855729⟩, 1856183), (⟨1856159, prime_1856159⟩, 1856613), (⟨1856599, prime_1856599⟩, 1857053),
    (⟨1857049, prime_1857049⟩, 1857503), (⟨1857481, prime_1857481⟩, 1857935), (⟨1857931, prime_1857931⟩, 1858385),
    (⟨1858369, prime_1858369⟩, 1858823), (⟨1858823, prime_1858823⟩, 1859277), (⟨1859269, prime_1859269⟩, 1859723),
    (⟨1859699, prime_1859699⟩, 1860153), (⟨1860143, prime_1860143⟩, 1860597), (⟨1860583, prime_1860583⟩, 1861037),
    (⟨1861033, prime_1861033⟩, 1861487), (⟨1861471, prime_1861471⟩, 1861925), (⟨1861921, prime_1861921⟩, 1862375),
    (⟨1862359, prime_1862359⟩, 1862813), (⟨1862797, prime_1862797⟩, 1863251), (⟨1863247, prime_1863247⟩, 1863702)] (by decide +kernel)

theorem gapBatch047 : ∀ x : ℕ, 1863703 ≤ x → x ≤ 1885044 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1863703 1885044 [
    (⟨1863683, prime_1863683⟩, 1864138), (⟨1864117, prime_1864117⟩, 1864572), (⟨1864571, prime_1864571⟩, 1865026),
    (⟨1865027, prime_1865027⟩, 1865482), (⟨1865471, prime_1865471⟩, 1865926), (⟨1865917, prime_1865917⟩, 1866372),
    (⟨1866373, prime_1866373⟩, 1866828), (⟨1866827, prime_1866827⟩, 1867282), (⟨1867259, prime_1867259⟩, 1867714),
    (⟨1867711, prime_1867711⟩, 1868166), (⟨1868159, prime_1868159⟩, 1868614), (⟨1868599, prime_1868599⟩, 1869054),
    (⟨1869053, prime_1869053⟩, 1869508), (⟨1869487, prime_1869487⟩, 1869942), (⟨1869929, prime_1869929⟩, 1870384),
    (⟨1870381, prime_1870381⟩, 1870836), (⟨1870829, prime_1870829⟩, 1871284), (⟨1871279, prime_1871279⟩, 1871734),
    (⟨1871713, prime_1871713⟩, 1872169), (⟨1872149, prime_1872149⟩, 1872605), (⟨1872589, prime_1872589⟩, 1873045),
    (⟨1873031, prime_1873031⟩, 1873487), (⟨1873471, prime_1873471⟩, 1873927), (⟨1873889, prime_1873889⟩, 1874345),
    (⟨1874317, prime_1874317⟩, 1874773), (⟨1874767, prime_1874767⟩, 1875223), (⟨1875191, prime_1875191⟩, 1875647),
    (⟨1875619, prime_1875619⟩, 1876075), (⟨1876073, prime_1876073⟩, 1876529), (⟨1876519, prime_1876519⟩, 1876975),
    (⟨1876951, prime_1876951⟩, 1877407), (⟨1877401, prime_1877401⟩, 1877857), (⟨1877857, prime_1877857⟩, 1878313),
    (⟨1878299, prime_1878299⟩, 1878755), (⟨1878733, prime_1878733⟩, 1879189), (⟨1879187, prime_1879187⟩, 1879643),
    (⟨1879643, prime_1879643⟩, 1880100), (⟨1880093, prime_1880093⟩, 1880550), (⟨1880551, prime_1880551⟩, 1881008),
    (⟨1880993, prime_1880993⟩, 1881450), (⟨1881431, prime_1881431⟩, 1881888), (⟨1881889, prime_1881889⟩, 1882346),
    (⟨1882327, prime_1882327⟩, 1882784), (⟨1882781, prime_1882781⟩, 1883238), (⟨1883237, prime_1883237⟩, 1883694),
    (⟨1883689, prime_1883689⟩, 1884146), (⟨1884133, prime_1884133⟩, 1884590), (⟨1884587, prime_1884587⟩, 1885044)] (by decide +kernel)

end GrahamPrimeGaps.Part07
