import GrahamGapCore

namespace GrahamPrimeGaps.Part08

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
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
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
private theorem prime_479 : Nat.Prime 479 := by norm_num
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

private theorem prime_709 : Nat.Prime 709 := by
  refine primeOfLucasCertificate 709 2 [(2, 2), (3, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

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

private theorem prime_769 : Nat.Prime 769 := by
  refine primeOfLucasCertificate 769 11 [(2, 8), (3, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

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

private theorem prime_857 : Nat.Prime 857 := by
  refine primeOfLucasCertificate 857 3 [(2, 3), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_863 : Nat.Prime 863 := by
  refine primeOfLucasCertificate 863 5 [(2, 1), (431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩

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

private theorem prime_1063 : Nat.Prime 1063 := by
  refine primeOfLucasCertificate 1063 3 [(2, 1), (3, 2), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1093 : Nat.Prime 1093 := by
  refine primeOfLucasCertificate 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_1117 : Nat.Prime 1117 := by
  refine primeOfLucasCertificate 1117 2 [(2, 2), (3, 2), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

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

private theorem prime_1163 : Nat.Prime 1163 := by
  refine primeOfLucasCertificate 1163 5 [(2, 1), (7, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_1171 : Nat.Prime 1171 := by
  refine primeOfLucasCertificate 1171 2 [(2, 1), (3, 2), (5, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_1187 : Nat.Prime 1187 := by
  refine primeOfLucasCertificate 1187 2 [(2, 1), (593, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_593, by reduce_mod_char; decide⟩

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

private theorem prime_1283 : Nat.Prime 1283 := by
  refine primeOfLucasCertificate 1283 2 [(2, 1), (641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_641, by reduce_mod_char; decide⟩

private theorem prime_1307 : Nat.Prime 1307 := by
  refine primeOfLucasCertificate 1307 2 [(2, 1), (653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_653, by reduce_mod_char; decide⟩

private theorem prime_1321 : Nat.Prime 1321 := by
  refine primeOfLucasCertificate 1321 13 [(2, 3), (3, 1), (5, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_1327 : Nat.Prime 1327 := by
  refine primeOfLucasCertificate 1327 3 [(2, 1), (3, 1), (13, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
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

private theorem prime_1447 : Nat.Prime 1447 := by
  refine primeOfLucasCertificate 1447 3 [(2, 1), (3, 1), (241, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩

private theorem prime_1459 : Nat.Prime 1459 := by
  refine primeOfLucasCertificate 1459 3 [(2, 1), (3, 6)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_1471 : Nat.Prime 1471 := by
  refine primeOfLucasCertificate 1471 6 [(2, 1), (3, 1), (5, 1), (7, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_1481 : Nat.Prime 1481 := by
  refine primeOfLucasCertificate 1481 3 [(2, 3), (5, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_1483 : Nat.Prime 1483 := by
  refine primeOfLucasCertificate 1483 2 [(2, 1), (3, 1), (13, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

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

private theorem prime_1559 : Nat.Prime 1559 := by
  refine primeOfLucasCertificate 1559 19 [(2, 1), (19, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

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

private theorem prime_1601 : Nat.Prime 1601 := by
  refine primeOfLucasCertificate 1601 3 [(2, 6), (5, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩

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

private theorem prime_1627 : Nat.Prime 1627 := by
  refine primeOfLucasCertificate 1627 3 [(2, 1), (3, 1), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_1669 : Nat.Prime 1669 := by
  refine primeOfLucasCertificate 1669 2 [(2, 2), (3, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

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

private theorem prime_1733 : Nat.Prime 1733 := by
  refine primeOfLucasCertificate 1733 2 [(2, 2), (433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_433, by reduce_mod_char; decide⟩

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

private theorem prime_1861 : Nat.Prime 1861 := by
  refine primeOfLucasCertificate 1861 2 [(2, 2), (3, 1), (5, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_1879 : Nat.Prime 1879 := by
  refine primeOfLucasCertificate 1879 6 [(2, 1), (3, 1), (313, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_313, by reduce_mod_char; decide⟩

private theorem prime_1907 : Nat.Prime 1907 := by
  refine primeOfLucasCertificate 1907 2 [(2, 1), (953, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_953, by reduce_mod_char; decide⟩

private theorem prime_1973 : Nat.Prime 1973 := by
  refine primeOfLucasCertificate 1973 2 [(2, 2), (17, 1), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_2003 : Nat.Prime 2003 := by
  refine primeOfLucasCertificate 2003 5 [(2, 1), (7, 1), (11, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_2017 : Nat.Prime 2017 := by
  refine primeOfLucasCertificate 2017 5 [(2, 5), (3, 2), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_2069 : Nat.Prime 2069 := by
  refine primeOfLucasCertificate 2069 2 [(2, 2), (11, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2113 : Nat.Prime 2113 := by
  refine primeOfLucasCertificate 2113 5 [(2, 6), (3, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_2179 : Nat.Prime 2179 := by
  refine primeOfLucasCertificate 2179 7 [(2, 1), (3, 2), (11, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_2281 : Nat.Prime 2281 := by
  refine primeOfLucasCertificate 2281 7 [(2, 3), (3, 1), (5, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_2309 : Nat.Prime 2309 := by
  refine primeOfLucasCertificate 2309 2 [(2, 2), (577, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_577, by reduce_mod_char; decide⟩

private theorem prime_2389 : Nat.Prime 2389 := by
  refine primeOfLucasCertificate 2389 2 [(2, 2), (3, 1), (199, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_199, by reduce_mod_char; decide⟩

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

private theorem prime_2621 : Nat.Prime 2621 := by
  refine primeOfLucasCertificate 2621 2 [(2, 2), (5, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_2719 : Nat.Prime 2719 := by
  refine primeOfLucasCertificate 2719 3 [(2, 1), (3, 2), (151, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩

private theorem prime_2729 : Nat.Prime 2729 := by
  refine primeOfLucasCertificate 2729 3 [(2, 3), (11, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_2741 : Nat.Prime 2741 := by
  refine primeOfLucasCertificate 2741 2 [(2, 2), (5, 1), (137, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩

private theorem prime_2801 : Nat.Prime 2801 := by
  refine primeOfLucasCertificate 2801 3 [(2, 4), (5, 2), (7, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_2897 : Nat.Prime 2897 := by
  refine primeOfLucasCertificate 2897 3 [(2, 4), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_2957 : Nat.Prime 2957 := by
  refine primeOfLucasCertificate 2957 2 [(2, 2), (739, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_739, by reduce_mod_char; decide⟩

private theorem prime_3163 : Nat.Prime 3163 := by
  refine primeOfLucasCertificate 3163 3 [(2, 1), (3, 1), (17, 1), (31, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩

private theorem prime_3167 : Nat.Prime 3167 := by
  refine primeOfLucasCertificate 3167 5 [(2, 1), (1583, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1583, by reduce_mod_char; decide⟩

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

private theorem prime_3253 : Nat.Prime 3253 := by
  refine primeOfLucasCertificate 3253 2 [(2, 2), (3, 1), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_3301 : Nat.Prime 3301 := by
  refine primeOfLucasCertificate 3301 6 [(2, 2), (3, 1), (5, 2), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_3313 : Nat.Prime 3313 := by
  refine primeOfLucasCertificate 3313 10 [(2, 4), (3, 2), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_3329 : Nat.Prime 3329 := by
  refine primeOfLucasCertificate 3329 3 [(2, 8), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_3359 : Nat.Prime 3359 := by
  refine primeOfLucasCertificate 3359 11 [(2, 1), (23, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_3433 : Nat.Prime 3433 := by
  refine primeOfLucasCertificate 3433 5 [(2, 3), (3, 1), (11, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_3467 : Nat.Prime 3467 := by
  refine primeOfLucasCertificate 3467 2 [(2, 1), (1733, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1733, by reduce_mod_char; decide⟩

private theorem prime_3469 : Nat.Prime 3469 := by
  refine primeOfLucasCertificate 3469 2 [(2, 2), (3, 1), (17, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_3533 : Nat.Prime 3533 := by
  refine primeOfLucasCertificate 3533 2 [(2, 2), (883, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_883, by reduce_mod_char; decide⟩

private theorem prime_3581 : Nat.Prime 3581 := by
  refine primeOfLucasCertificate 3581 2 [(2, 2), (5, 1), (179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_179, by reduce_mod_char; decide⟩

private theorem prime_3637 : Nat.Prime 3637 := by
  refine primeOfLucasCertificate 3637 2 [(2, 2), (3, 2), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_3697 : Nat.Prime 3697 := by
  refine primeOfLucasCertificate 3697 5 [(2, 4), (3, 1), (7, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_3851 : Nat.Prime 3851 := by
  refine primeOfLucasCertificate 3851 2 [(2, 1), (5, 2), (7, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_3881 : Nat.Prime 3881 := by
  refine primeOfLucasCertificate 3881 13 [(2, 3), (5, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_3947 : Nat.Prime 3947 := by
  refine primeOfLucasCertificate 3947 2 [(2, 1), (1973, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1973, by reduce_mod_char; decide⟩

private theorem prime_4007 : Nat.Prime 4007 := by
  refine primeOfLucasCertificate 4007 5 [(2, 1), (2003, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2003, by reduce_mod_char; decide⟩

private theorem prime_4019 : Nat.Prime 4019 := by
  refine primeOfLucasCertificate 4019 2 [(2, 1), (7, 2), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_4139 : Nat.Prime 4139 := by
  refine primeOfLucasCertificate 4139 2 [(2, 1), (2069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2069, by reduce_mod_char; decide⟩

private theorem prime_4153 : Nat.Prime 4153 := by
  refine primeOfLucasCertificate 4153 5 [(2, 3), (3, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_4177 : Nat.Prime 4177 := by
  refine primeOfLucasCertificate 4177 5 [(2, 4), (3, 2), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_4211 : Nat.Prime 4211 := by
  refine primeOfLucasCertificate 4211 6 [(2, 1), (5, 1), (421, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_421, by reduce_mod_char; decide⟩

private theorem prime_4271 : Nat.Prime 4271 := by
  refine primeOfLucasCertificate 4271 7 [(2, 1), (5, 1), (7, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_4339 : Nat.Prime 4339 := by
  refine primeOfLucasCertificate 4339 10 [(2, 1), (3, 2), (241, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩

private theorem prime_4519 : Nat.Prime 4519 := by
  refine primeOfLucasCertificate 4519 3 [(2, 1), (3, 2), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_4657 : Nat.Prime 4657 := by
  refine primeOfLucasCertificate 4657 15 [(2, 4), (3, 1), (97, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩

private theorem prime_4793 : Nat.Prime 4793 := by
  refine primeOfLucasCertificate 4793 3 [(2, 3), (599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_599, by reduce_mod_char; decide⟩

private theorem prime_4919 : Nat.Prime 4919 := by
  refine primeOfLucasCertificate 4919 13 [(2, 1), (2459, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_2459, by reduce_mod_char; decide⟩

private theorem prime_5231 : Nat.Prime 5231 := by
  refine primeOfLucasCertificate 5231 7 [(2, 1), (5, 1), (523, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_523, by reduce_mod_char; decide⟩

private theorem prime_5381 : Nat.Prime 5381 := by
  refine primeOfLucasCertificate 5381 3 [(2, 2), (5, 1), (269, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_269, by reduce_mod_char; decide⟩

private theorem prime_5443 : Nat.Prime 5443 := by
  refine primeOfLucasCertificate 5443 2 [(2, 1), (3, 1), (907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_907, by reduce_mod_char; decide⟩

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

private theorem prime_5741 : Nat.Prime 5741 := by
  refine primeOfLucasCertificate 5741 2 [(2, 2), (5, 1), (7, 1), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_5801 : Nat.Prime 5801 := by
  refine primeOfLucasCertificate 5801 3 [(2, 3), (5, 2), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_5849 : Nat.Prime 5849 := by
  refine primeOfLucasCertificate 5849 3 [(2, 3), (17, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_6079 : Nat.Prime 6079 := by
  refine primeOfLucasCertificate 6079 17 [(2, 1), (3, 1), (1013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1013, by reduce_mod_char; decide⟩

private theorem prime_6089 : Nat.Prime 6089 := by
  refine primeOfLucasCertificate 6089 3 [(2, 3), (761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_761, by reduce_mod_char; decide⟩

private theorem prime_6133 : Nat.Prime 6133 := by
  refine primeOfLucasCertificate 6133 5 [(2, 2), (3, 1), (7, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_6551 : Nat.Prime 6551 := by
  refine primeOfLucasCertificate 6551 17 [(2, 1), (5, 2), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_6563 : Nat.Prime 6563 := by
  refine primeOfLucasCertificate 6563 5 [(2, 1), (17, 1), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_6659 : Nat.Prime 6659 := by
  refine primeOfLucasCertificate 6659 2 [(2, 1), (3329, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3329, by reduce_mod_char; decide⟩

private theorem prime_6719 : Nat.Prime 6719 := by
  refine primeOfLucasCertificate 6719 11 [(2, 1), (3359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3359, by reduce_mod_char; decide⟩

private theorem prime_6883 : Nat.Prime 6883 := by
  refine primeOfLucasCertificate 6883 2 [(2, 1), (3, 1), (31, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_7057 : Nat.Prime 7057 := by
  refine primeOfLucasCertificate 7057 5 [(2, 4), (3, 2), (7, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩

private theorem prime_7451 : Nat.Prime 7451 := by
  refine primeOfLucasCertificate 7451 2 [(2, 1), (5, 2), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_7457 : Nat.Prime 7457 := by
  refine primeOfLucasCertificate 7457 3 [(2, 5), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_7481 : Nat.Prime 7481 := by
  refine primeOfLucasCertificate 7481 6 [(2, 3), (5, 1), (11, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_7573 : Nat.Prime 7573 := by
  refine primeOfLucasCertificate 7573 2 [(2, 2), (3, 1), (631, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_631, by reduce_mod_char; decide⟩

private theorem prime_7927 : Nat.Prime 7927 := by
  refine primeOfLucasCertificate 7927 3 [(2, 1), (3, 1), (1321, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1321, by reduce_mod_char; decide⟩

private theorem prime_8009 : Nat.Prime 8009 := by
  refine primeOfLucasCertificate 8009 3 [(2, 3), (7, 1), (11, 1), (13, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩

private theorem prime_8017 : Nat.Prime 8017 := by
  refine primeOfLucasCertificate 8017 5 [(2, 4), (3, 1), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_8111 : Nat.Prime 8111 := by
  refine primeOfLucasCertificate 8111 11 [(2, 1), (5, 1), (811, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_811, by reduce_mod_char; decide⟩

private theorem prime_8297 : Nat.Prime 8297 := by
  refine primeOfLucasCertificate 8297 3 [(2, 3), (17, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_8803 : Nat.Prime 8803 := by
  refine primeOfLucasCertificate 8803 2 [(2, 1), (3, 3), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_9011 : Nat.Prime 9011 := by
  refine primeOfLucasCertificate 9011 2 [(2, 1), (5, 1), (17, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_9587 : Nat.Prime 9587 := by
  refine primeOfLucasCertificate 9587 2 [(2, 1), (4793, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_4793, by reduce_mod_char; decide⟩

private theorem prime_9613 : Nat.Prime 9613 := by
  refine primeOfLucasCertificate 9613 2 [(2, 2), (3, 3), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_9679 : Nat.Prime 9679 := by
  refine primeOfLucasCertificate 9679 3 [(2, 1), (3, 1), (1613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1613, by reduce_mod_char; decide⟩

private theorem prime_9871 : Nat.Prime 9871 := by
  refine primeOfLucasCertificate 9871 3 [(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_10177 : Nat.Prime 10177 := by
  refine primeOfLucasCertificate 10177 7 [(2, 6), (3, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_10457 : Nat.Prime 10457 := by
  refine primeOfLucasCertificate 10457 3 [(2, 3), (1307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1307, by reduce_mod_char; decide⟩

private theorem prime_10463 : Nat.Prime 10463 := by
  refine primeOfLucasCertificate 10463 5 [(2, 1), (5231, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5231, by reduce_mod_char; decide⟩

private theorem prime_10487 : Nat.Prime 10487 := by
  refine primeOfLucasCertificate 10487 5 [(2, 1), (7, 2), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_10499 : Nat.Prime 10499 := by
  refine primeOfLucasCertificate 10499 2 [(2, 1), (29, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_11113 : Nat.Prime 11113 := by
  refine primeOfLucasCertificate 11113 13 [(2, 3), (3, 1), (463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_463, by reduce_mod_char; decide⟩

private theorem prime_11351 : Nat.Prime 11351 := by
  refine primeOfLucasCertificate 11351 7 [(2, 1), (5, 2), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_11437 : Nat.Prime 11437 := by
  refine primeOfLucasCertificate 11437 2 [(2, 2), (3, 1), (953, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_953, by reduce_mod_char; decide⟩

private theorem prime_11731 : Nat.Prime 11731 := by
  refine primeOfLucasCertificate 11731 3 [(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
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

private theorem prime_12289 : Nat.Prime 12289 := by
  refine primeOfLucasCertificate 12289 11 [(2, 12), (3, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩

private theorem prime_12641 : Nat.Prime 12641 := by
  refine primeOfLucasCertificate 12641 3 [(2, 5), (5, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_13033 : Nat.Prime 13033 := by
  refine primeOfLucasCertificate 13033 5 [(2, 3), (3, 2), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_13127 : Nat.Prime 13127 := by
  refine primeOfLucasCertificate 13127 5 [(2, 1), (6563, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_6563, by reduce_mod_char; decide⟩

private theorem prime_13177 : Nat.Prime 13177 := by
  refine primeOfLucasCertificate 13177 5 [(2, 3), (3, 3), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_14461 : Nat.Prime 14461 := by
  refine primeOfLucasCertificate 14461 2 [(2, 2), (3, 1), (5, 1), (241, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_241, by reduce_mod_char; decide⟩

private theorem prime_14831 : Nat.Prime 14831 := by
  refine primeOfLucasCertificate 14831 11 [(2, 1), (5, 1), (1483, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1483, by reduce_mod_char; decide⟩

private theorem prime_15013 : Nat.Prime 15013 := by
  refine primeOfLucasCertificate 15013 2 [(2, 2), (3, 3), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_15217 : Nat.Prime 15217 := by
  refine primeOfLucasCertificate 15217 10 [(2, 4), (3, 1), (317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩

private theorem prime_15727 : Nat.Prime 15727 := by
  refine primeOfLucasCertificate 15727 3 [(2, 1), (3, 1), (2621, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2621, by reduce_mod_char; decide⟩

private theorem prime_17443 : Nat.Prime 17443 := by
  refine primeOfLucasCertificate 17443 2 [(2, 1), (3, 3), (17, 1), (19, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩

private theorem prime_17491 : Nat.Prime 17491 := by
  refine primeOfLucasCertificate 17491 3 [(2, 1), (3, 1), (5, 1), (11, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_18541 : Nat.Prime 18541 := by
  refine primeOfLucasCertificate 18541 6 [(2, 2), (3, 2), (5, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_20129 : Nat.Prime 20129 := by
  refine primeOfLucasCertificate 20129 3 [(2, 5), (17, 1), (37, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩

private theorem prime_20681 : Nat.Prime 20681 := by
  refine primeOfLucasCertificate 20681 3 [(2, 3), (5, 1), (11, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_21023 : Nat.Prime 21023 := by
  refine primeOfLucasCertificate 21023 5 [(2, 1), (23, 1), (457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_457, by reduce_mod_char; decide⟩

private theorem prime_23563 : Nat.Prime 23563 := by
  refine primeOfLucasCertificate 23563 2 [(2, 1), (3, 2), (7, 1), (11, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_25121 : Nat.Prime 25121 := by
  refine primeOfLucasCertificate 25121 3 [(2, 5), (5, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_26317 : Nat.Prime 26317 := by
  refine primeOfLucasCertificate 26317 6 [(2, 2), (3, 2), (17, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_26423 : Nat.Prime 26423 := by
  refine primeOfLucasCertificate 26423 5 [(2, 1), (11, 1), (1201, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1201, by reduce_mod_char; decide⟩

private theorem prime_26573 : Nat.Prime 26573 := by
  refine primeOfLucasCertificate 26573 2 [(2, 2), (7, 1), (13, 1), (73, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_73, by reduce_mod_char; decide⟩

private theorem prime_27271 : Nat.Prime 27271 := by
  refine primeOfLucasCertificate 27271 6 [(2, 1), (3, 3), (5, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_32069 : Nat.Prime 32069 := by
  refine primeOfLucasCertificate 32069 2 [(2, 2), (8017, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_8017, by reduce_mod_char; decide⟩

private theorem prime_32363 : Nat.Prime 32363 := by
  refine primeOfLucasCertificate 32363 2 [(2, 1), (11, 1), (1471, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1471, by reduce_mod_char; decide⟩

private theorem prime_32801 : Nat.Prime 32801 := by
  refine primeOfLucasCertificate 32801 3 [(2, 5), (5, 2), (41, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩

private theorem prime_33331 : Nat.Prime 33331 := by
  refine primeOfLucasCertificate 33331 3 [(2, 1), (3, 1), (5, 1), (11, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_33409 : Nat.Prime 33409 := by
  refine primeOfLucasCertificate 33409 7 [(2, 7), (3, 2), (29, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩

private theorem prime_33769 : Nat.Prime 33769 := by
  refine primeOfLucasCertificate 33769 11 [(2, 3), (3, 2), (7, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_37217 : Nat.Prime 37217 := by
  refine primeOfLucasCertificate 37217 3 [(2, 5), (1163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_1163, by reduce_mod_char; decide⟩

private theorem prime_37243 : Nat.Prime 37243 := by
  refine primeOfLucasCertificate 37243 2 [(2, 1), (3, 2), (2069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_2069, by reduce_mod_char; decide⟩

private theorem prime_39541 : Nat.Prime 39541 := by
  refine primeOfLucasCertificate 39541 2 [(2, 2), (3, 1), (5, 1), (659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_659, by reduce_mod_char; decide⟩

private theorem prime_39863 : Nat.Prime 39863 := by
  refine primeOfLucasCertificate 39863 5 [(2, 1), (19, 1), (1049, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_1049, by reduce_mod_char; decide⟩

private theorem prime_40559 : Nat.Prime 40559 := by
  refine primeOfLucasCertificate 40559 7 [(2, 1), (7, 1), (2897, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2897, by reduce_mod_char; decide⟩

private theorem prime_40709 : Nat.Prime 40709 := by
  refine primeOfLucasCertificate 40709 2 [(2, 2), (10177, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_10177, by reduce_mod_char; decide⟩

private theorem prime_40897 : Nat.Prime 40897 := by
  refine primeOfLucasCertificate 40897 5 [(2, 6), (3, 2), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_41077 : Nat.Prime 41077 := by
  refine primeOfLucasCertificate 41077 2 [(2, 2), (3, 2), (7, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_41399 : Nat.Prime 41399 := by
  refine primeOfLucasCertificate 41399 7 [(2, 1), (7, 1), (2957, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2957, by reduce_mod_char; decide⟩

private theorem prime_41659 : Nat.Prime 41659 := by
  refine primeOfLucasCertificate 41659 3 [(2, 1), (3, 1), (53, 1), (131, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_131, by reduce_mod_char; decide⟩

private theorem prime_46093 : Nat.Prime 46093 := by
  refine primeOfLucasCertificate 46093 2 [(2, 2), (3, 1), (23, 1), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_46471 : Nat.Prime 46471 := by
  refine primeOfLucasCertificate 46471 3 [(2, 1), (3, 1), (5, 1), (1549, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_1549, by reduce_mod_char; decide⟩

private theorem prime_46601 : Nat.Prime 46601 := by
  refine primeOfLucasCertificate 46601 3 [(2, 3), (5, 2), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_47939 : Nat.Prime 47939 := by
  refine primeOfLucasCertificate 47939 2 [(2, 1), (11, 1), (2179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_2179, by reduce_mod_char; decide⟩

private theorem prime_48239 : Nat.Prime 48239 := by
  refine primeOfLucasCertificate 48239 7 [(2, 1), (89, 1), (271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩

private theorem prime_49463 : Nat.Prime 49463 := by
  refine primeOfLucasCertificate 49463 5 [(2, 1), (7, 1), (3533, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3533, by reduce_mod_char; decide⟩

private theorem prime_53147 : Nat.Prime 53147 := by
  refine primeOfLucasCertificate 53147 2 [(2, 1), (26573, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_26573, by reduce_mod_char; decide⟩

private theorem prime_54443 : Nat.Prime 54443 := by
  refine primeOfLucasCertificate 54443 2 [(2, 1), (163, 1), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_59083 : Nat.Prime 59083 := by
  refine primeOfLucasCertificate 59083 2 [(2, 1), (3, 1), (43, 1), (229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩

private theorem prime_61121 : Nat.Prime 61121 := by
  refine primeOfLucasCertificate 61121 3 [(2, 6), (5, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_61331 : Nat.Prime 61331 := by
  refine primeOfLucasCertificate 61331 2 [(2, 1), (5, 1), (6133, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_6133, by reduce_mod_char; decide⟩

private theorem prime_63761 : Nat.Prime 63761 := by
  refine primeOfLucasCertificate 63761 3 [(2, 4), (5, 1), (797, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_797, by reduce_mod_char; decide⟩

private theorem prime_65921 : Nat.Prime 65921 := by
  refine primeOfLucasCertificate 65921 3 [(2, 7), (5, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_66089 : Nat.Prime 66089 := by
  refine primeOfLucasCertificate 66089 3 [(2, 3), (11, 1), (751, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_751, by reduce_mod_char; decide⟩

private theorem prime_66361 : Nat.Prime 66361 := by
  refine primeOfLucasCertificate 66361 17 [(2, 3), (3, 1), (5, 1), (7, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_69739 : Nat.Prime 69739 := by
  refine primeOfLucasCertificate 69739 2 [(2, 1), (3, 1), (59, 1), (197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩

private theorem prime_71809 : Nat.Prime 71809 := by
  refine primeOfLucasCertificate 71809 7 [(2, 7), (3, 1), (11, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_73883 : Nat.Prime 73883 := by
  refine primeOfLucasCertificate 73883 2 [(2, 1), (17, 1), (41, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_74843 : Nat.Prime 74843 := by
  refine primeOfLucasCertificate 74843 2 [(2, 1), (23, 1), (1627, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_1627, by reduce_mod_char; decide⟩

private theorem prime_79063 : Nat.Prime 79063 := by
  refine primeOfLucasCertificate 79063 5 [(2, 1), (3, 1), (13177, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13177, by reduce_mod_char; decide⟩

private theorem prime_80681 : Nat.Prime 80681 := by
  refine primeOfLucasCertificate 80681 3 [(2, 3), (5, 1), (2017, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_2017, by reduce_mod_char; decide⟩

private theorem prime_80833 : Nat.Prime 80833 := by
  refine primeOfLucasCertificate 80833 5 [(2, 6), (3, 1), (421, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_421, by reduce_mod_char; decide⟩

private theorem prime_81533 : Nat.Prime 81533 := by
  refine primeOfLucasCertificate 81533 3 [(2, 2), (11, 1), (17, 1), (109, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩

private theorem prime_81701 : Nat.Prime 81701 := by
  refine primeOfLucasCertificate 81701 2 [(2, 2), (5, 2), (19, 1), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_82837 : Nat.Prime 82837 := by
  refine primeOfLucasCertificate 82837 2 [(2, 2), (3, 3), (13, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_86599 : Nat.Prime 86599 := by
  refine primeOfLucasCertificate 86599 3 [(2, 1), (3, 2), (17, 1), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_88513 : Nat.Prime 88513 := by
  refine primeOfLucasCertificate 88513 10 [(2, 6), (3, 1), (461, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_461, by reduce_mod_char; decide⟩

private theorem prime_89293 : Nat.Prime 89293 := by
  refine primeOfLucasCertificate 89293 5 [(2, 2), (3, 1), (7, 1), (1063, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_1063, by reduce_mod_char; decide⟩

private theorem prime_96479 : Nat.Prime 96479 := by
  refine primeOfLucasCertificate 96479 11 [(2, 1), (48239, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_48239, by reduce_mod_char; decide⟩

private theorem prime_98927 : Nat.Prime 98927 := by
  refine primeOfLucasCertificate 98927 5 [(2, 1), (49463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_49463, by reduce_mod_char; decide⟩

private theorem prime_99041 : Nat.Prime 99041 := by
  refine primeOfLucasCertificate 99041 6 [(2, 5), (5, 1), (619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_619, by reduce_mod_char; decide⟩

private theorem prime_105367 : Nat.Prime 105367 := by
  refine primeOfLucasCertificate 105367 3 [(2, 1), (3, 1), (17, 1), (1033, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1033, by reduce_mod_char; decide⟩

private theorem prime_105667 : Nat.Prime 105667 := by
  refine primeOfLucasCertificate 105667 3 [(2, 1), (3, 1), (11, 1), (1601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1601, by reduce_mod_char; decide⟩

private theorem prime_106921 : Nat.Prime 106921 := by
  refine primeOfLucasCertificate 106921 14 [(2, 3), (3, 5), (5, 1), (11, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩

private theorem prime_108359 : Nat.Prime 108359 := by
  refine primeOfLucasCertificate 108359 11 [(2, 1), (17, 1), (3187, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3187, by reduce_mod_char; decide⟩

private theorem prime_108457 : Nat.Prime 108457 := by
  refine primeOfLucasCertificate 108457 5 [(2, 3), (3, 1), (4519, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_4519, by reduce_mod_char; decide⟩

private theorem prime_110501 : Nat.Prime 110501 := by
  refine primeOfLucasCertificate 110501 2 [(2, 2), (5, 3), (13, 1), (17, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩

private theorem prime_118453 : Nat.Prime 118453 := by
  refine primeOfLucasCertificate 118453 5 [(2, 2), (3, 1), (9871, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_9871, by reduce_mod_char; decide⟩

private theorem prime_121591 : Nat.Prime 121591 := by
  refine primeOfLucasCertificate 121591 3 [(2, 1), (3, 2), (5, 1), (7, 1), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_137957 : Nat.Prime 137957 := by
  refine primeOfLucasCertificate 137957 2 [(2, 2), (7, 1), (13, 1), (379, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_379, by reduce_mod_char; decide⟩

private theorem prime_143159 : Nat.Prime 143159 := by
  refine primeOfLucasCertificate 143159 7 [(2, 1), (31, 1), (2309, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_2309, by reduce_mod_char; decide⟩

private theorem prime_157271 : Nat.Prime 157271 := by
  refine primeOfLucasCertificate 157271 7 [(2, 1), (5, 1), (15727, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_15727, by reduce_mod_char; decide⟩

private theorem prime_158201 : Nat.Prime 158201 := by
  refine primeOfLucasCertificate 158201 3 [(2, 3), (5, 2), (7, 1), (113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩

private theorem prime_158351 : Nat.Prime 158351 := by
  refine primeOfLucasCertificate 158351 13 [(2, 1), (5, 2), (3167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3167, by reduce_mod_char; decide⟩

private theorem prime_161363 : Nat.Prime 161363 := by
  refine primeOfLucasCertificate 161363 2 [(2, 1), (80681, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_80681, by reduce_mod_char; decide⟩

private theorem prime_161969 : Nat.Prime 161969 := by
  refine primeOfLucasCertificate 161969 3 [(2, 4), (53, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_163403 : Nat.Prime 163403 := by
  refine primeOfLucasCertificate 163403 2 [(2, 1), (81701, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_81701, by reduce_mod_char; decide⟩

private theorem prime_164309 : Nat.Prime 164309 := by
  refine primeOfLucasCertificate 164309 2 [(2, 2), (41077, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41077, by reduce_mod_char; decide⟩

private theorem prime_165941 : Nat.Prime 165941 := by
  refine primeOfLucasCertificate 165941 7 [(2, 2), (5, 1), (8297, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_8297, by reduce_mod_char; decide⟩

private theorem prime_188767 : Nat.Prime 188767 := by
  refine primeOfLucasCertificate 188767 3 [(2, 1), (3, 2), (10487, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_10487, by reduce_mod_char; decide⟩

private theorem prime_188857 : Nat.Prime 188857 := by
  refine primeOfLucasCertificate 188857 5 [(2, 3), (3, 2), (43, 1), (61, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩

private theorem prime_188983 : Nat.Prime 188983 := by
  refine primeOfLucasCertificate 188983 3 [(2, 1), (3, 2), (10499, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_10499, by reduce_mod_char; decide⟩

private theorem prime_237977 : Nat.Prime 237977 := by
  refine primeOfLucasCertificate 237977 3 [(2, 3), (151, 1), (197, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_151, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩

private theorem prime_238877 : Nat.Prime 238877 := by
  refine primeOfLucasCertificate 238877 2 [(2, 2), (11, 1), (61, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_240797 : Nat.Prime 240797 := by
  refine primeOfLucasCertificate 240797 2 [(2, 2), (37, 1), (1627, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_1627, by reduce_mod_char; decide⟩

private theorem prime_249779 : Nat.Prime 249779 := by
  refine primeOfLucasCertificate 249779 2 [(2, 1), (71, 1), (1759, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩
  · exact ⟨prime_1759, by reduce_mod_char; decide⟩

private theorem prime_316403 : Nat.Prime 316403 := by
  refine primeOfLucasCertificate 316403 2 [(2, 1), (158201, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_158201, by reduce_mod_char; decide⟩

private theorem prime_316703 : Nat.Prime 316703 := by
  refine primeOfLucasCertificate 316703 5 [(2, 1), (158351, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_158351, by reduce_mod_char; decide⟩

private theorem prime_317077 : Nat.Prime 317077 := by
  refine primeOfLucasCertificate 317077 5 [(2, 2), (3, 1), (26423, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_26423, by reduce_mod_char; decide⟩

private theorem prime_317453 : Nat.Prime 317453 := by
  refine primeOfLucasCertificate 317453 2 [(2, 2), (19, 1), (4177, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_4177, by reduce_mod_char; decide⟩

private theorem prime_318653 : Nat.Prime 318653 := by
  refine primeOfLucasCertificate 318653 2 [(2, 2), (29, 1), (41, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_321443 : Nat.Prime 321443 := by
  refine primeOfLucasCertificate 321443 2 [(2, 1), (11, 1), (19, 1), (769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_769, by reduce_mod_char; decide⟩

private theorem prime_321823 : Nat.Prime 321823 := by
  refine primeOfLucasCertificate 321823 3 [(2, 1), (3, 2), (19, 1), (941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_941, by reduce_mod_char; decide⟩

private theorem prime_322501 : Nat.Prime 322501 := by
  refine primeOfLucasCertificate 322501 2 [(2, 2), (3, 1), (5, 4), (43, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩

private theorem prime_323333 : Nat.Prime 323333 := by
  refine primeOfLucasCertificate 323333 2 [(2, 2), (80833, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_80833, by reduce_mod_char; decide⟩

private theorem prime_324473 : Nat.Prime 324473 := by
  refine primeOfLucasCertificate 324473 3 [(2, 3), (40559, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_40559, by reduce_mod_char; decide⟩

private theorem prime_325153 : Nat.Prime 325153 := by
  refine primeOfLucasCertificate 325153 5 [(2, 5), (3, 2), (1129, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_1129, by reduce_mod_char; decide⟩

private theorem prime_326581 : Nat.Prime 326581 := by
  refine primeOfLucasCertificate 326581 7 [(2, 2), (3, 1), (5, 1), (5443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5443, by reduce_mod_char; decide⟩

private theorem prime_326947 : Nat.Prime 326947 := by
  refine primeOfLucasCertificate 326947 2 [(2, 1), (3, 1), (29, 1), (1879, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_1879, by reduce_mod_char; decide⟩

private theorem prime_327023 : Nat.Prime 327023 := by
  refine primeOfLucasCertificate 327023 5 [(2, 1), (113, 1), (1447, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_1447, by reduce_mod_char; decide⟩

private theorem prime_330061 : Nat.Prime 330061 := by
  refine primeOfLucasCertificate 330061 2 [(2, 2), (3, 1), (5, 1), (5501, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_5501, by reduce_mod_char; decide⟩

private theorem prime_334493 : Nat.Prime 334493 := by
  refine primeOfLucasCertificate 334493 2 [(2, 2), (17, 1), (4919, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_4919, by reduce_mod_char; decide⟩

private theorem prime_473471 : Nat.Prime 473471 := by
  refine primeOfLucasCertificate 473471 11 [(2, 1), (5, 1), (113, 1), (419, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_419, by reduce_mod_char; decide⟩

private theorem prime_473923 : Nat.Prime 473923 := by
  refine primeOfLucasCertificate 473923 2 [(2, 1), (3, 2), (113, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_474379 : Nat.Prime 474379 := by
  refine primeOfLucasCertificate 474379 3 [(2, 1), (3, 1), (79063, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79063, by reduce_mod_char; decide⟩

private theorem prime_475729 : Nat.Prime 475729 := by
  refine primeOfLucasCertificate 475729 13 [(2, 4), (3, 1), (11, 1), (17, 1), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_494749 : Nat.Prime 494749 := by
  refine primeOfLucasCertificate 494749 2 [(2, 2), (3, 5), (509, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_509, by reduce_mod_char; decide⟩

private theorem prime_496789 : Nat.Prime 496789 := by
  refine primeOfLucasCertificate 496789 2 [(2, 2), (3, 1), (41399, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41399, by reduce_mod_char; decide⟩

private theorem prime_500713 : Nat.Prime 500713 := by
  refine primeOfLucasCertificate 500713 7 [(2, 3), (3, 1), (31, 1), (673, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_673, by reduce_mod_char; decide⟩

private theorem prime_942521 : Nat.Prime 942521 := by
  refine primeOfLucasCertificate 942521 3 [(2, 3), (5, 1), (23563, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_23563, by reduce_mod_char; decide⟩

private theorem prime_946943 : Nat.Prime 946943 := by
  refine primeOfLucasCertificate 946943 5 [(2, 1), (473471, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_473471, by reduce_mod_char; decide⟩

private theorem prime_950783 : Nat.Prime 950783 := by
  refine primeOfLucasCertificate 950783 5 [(2, 1), (7, 1), (113, 1), (601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_601, by reduce_mod_char; decide⟩

private theorem prime_953261 : Nat.Prime 953261 := by
  refine primeOfLucasCertificate 953261 2 [(2, 2), (5, 1), (7, 1), (11, 1), (619, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_619, by reduce_mod_char; decide⟩

private theorem prime_954599 : Nat.Prime 954599 := by
  refine primeOfLucasCertificate 954599 7 [(2, 1), (19, 1), (25121, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_25121, by reduce_mod_char; decide⟩

private theorem prime_961841 : Nat.Prime 961841 := by
  refine primeOfLucasCertificate 961841 7 [(2, 4), (5, 1), (11, 1), (1093, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1093, by reduce_mod_char; decide⟩

private theorem prime_963419 : Nat.Prime 963419 := by
  refine primeOfLucasCertificate 963419 2 [(2, 1), (31, 1), (41, 1), (379, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_379, by reduce_mod_char; decide⟩

private theorem prime_967289 : Nat.Prime 967289 := by
  refine primeOfLucasCertificate 967289 13 [(2, 3), (7, 1), (23, 1), (751, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_751, by reduce_mod_char; decide⟩

private theorem prime_967721 : Nat.Prime 967721 := by
  refine primeOfLucasCertificate 967721 3 [(2, 3), (5, 1), (13, 1), (1861, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_1861, by reduce_mod_char; decide⟩

private theorem prime_984491 : Nat.Prime 984491 := by
  refine primeOfLucasCertificate 984491 2 [(2, 1), (5, 1), (13, 1), (7573, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_7573, by reduce_mod_char; decide⟩

private theorem prime_986543 : Nat.Prime 986543 := by
  refine primeOfLucasCertificate 986543 5 [(2, 1), (41, 1), (53, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_987911 : Nat.Prime 987911 := by
  refine primeOfLucasCertificate 987911 11 [(2, 1), (5, 1), (7, 1), (11, 1), (1283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1283, by reduce_mod_char; decide⟩

private theorem prime_1885043 : Nat.Prime 1885043 := by
  refine primeOfLucasCertificate 1885043 2 [(2, 1), (942521, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_942521, by reduce_mod_char; decide⟩

private theorem prime_1885501 : Nat.Prime 1885501 := by
  refine primeOfLucasCertificate 1885501 11 [(2, 2), (3, 2), (5, 3), (419, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_419, by reduce_mod_char; decide⟩

private theorem prime_1885943 : Nat.Prime 1885943 := by
  refine primeOfLucasCertificate 1885943 5 [(2, 1), (137, 1), (6883, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_137, by reduce_mod_char; decide⟩
  · exact ⟨prime_6883, by reduce_mod_char; decide⟩

private theorem prime_1886389 : Nat.Prime 1886389 := by
  refine primeOfLucasCertificate 1886389 6 [(2, 2), (3, 1), (7, 1), (17, 1), (1321, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1321, by reduce_mod_char; decide⟩

private theorem prime_1886821 : Nat.Prime 1886821 := by
  refine primeOfLucasCertificate 1886821 2 [(2, 2), (3, 1), (5, 1), (13, 1), (41, 1), (59, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩

private theorem prime_1887253 : Nat.Prime 1887253 := by
  refine primeOfLucasCertificate 1887253 2 [(2, 2), (3, 1), (157271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_157271, by reduce_mod_char; decide⟩

private theorem prime_1887671 : Nat.Prime 1887671 := by
  refine primeOfLucasCertificate 1887671 7 [(2, 1), (5, 1), (188767, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_188767, by reduce_mod_char; decide⟩

private theorem prime_1888129 : Nat.Prime 1888129 := by
  refine primeOfLucasCertificate 1888129 14 [(2, 7), (3, 2), (11, 1), (149, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩

private theorem prime_1888571 : Nat.Prime 1888571 := by
  refine primeOfLucasCertificate 1888571 2 [(2, 1), (5, 1), (188857, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_188857, by reduce_mod_char; decide⟩

private theorem prime_1889029 : Nat.Prime 1889029 := by
  refine primeOfLucasCertificate 1889029 2 [(2, 2), (3, 3), (17491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17491, by reduce_mod_char; decide⟩

private theorem prime_1889483 : Nat.Prime 1889483 := by
  refine primeOfLucasCertificate 1889483 5 [(2, 1), (7, 1), (17, 2), (467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_467, by reduce_mod_char; decide⟩

private theorem prime_1889831 : Nat.Prime 1889831 := by
  refine primeOfLucasCertificate 1889831 11 [(2, 1), (5, 1), (188983, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_188983, by reduce_mod_char; decide⟩

private theorem prime_1890289 : Nat.Prime 1890289 := by
  refine primeOfLucasCertificate 1890289 13 [(2, 4), (3, 2), (13127, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13127, by reduce_mod_char; decide⟩

private theorem prime_1890743 : Nat.Prime 1890743 := by
  refine primeOfLucasCertificate 1890743 7 [(2, 1), (7, 1), (29, 1), (4657, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_4657, by reduce_mod_char; decide⟩

private theorem prime_1891189 : Nat.Prime 1891189 := by
  refine primeOfLucasCertificate 1891189 7 [(2, 2), (3, 4), (13, 1), (449, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_449, by reduce_mod_char; decide⟩

private theorem prime_1891639 : Nat.Prime 1891639 := by
  refine primeOfLucasCertificate 1891639 3 [(2, 1), (3, 2), (7, 1), (15013, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_15013, by reduce_mod_char; decide⟩

private theorem prime_1892089 : Nat.Prime 1892089 := by
  refine primeOfLucasCertificate 1892089 7 [(2, 3), (3, 2), (11, 1), (2389, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_2389, by reduce_mod_char; decide⟩

private theorem prime_1892537 : Nat.Prime 1892537 := by
  refine primeOfLucasCertificate 1892537 3 [(2, 3), (181, 1), (1307, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩
  · exact ⟨prime_1307, by reduce_mod_char; decide⟩

private theorem prime_1892983 : Nat.Prime 1892983 := by
  refine primeOfLucasCertificate 1892983 3 [(2, 1), (3, 1), (7, 1), (13, 1), (3467, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_3467, by reduce_mod_char; decide⟩

private theorem prime_1893431 : Nat.Prime 1893431 := by
  refine primeOfLucasCertificate 1893431 13 [(2, 1), (5, 1), (7, 1), (11, 1), (2459, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_2459, by reduce_mod_char; decide⟩

private theorem prime_1893887 : Nat.Prime 1893887 := by
  refine primeOfLucasCertificate 1893887 5 [(2, 1), (946943, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_946943, by reduce_mod_char; decide⟩

private theorem prime_1894339 : Nat.Prime 1894339 := by
  refine primeOfLucasCertificate 1894339 2 [(2, 1), (3, 2), (19, 1), (29, 1), (191, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_191, by reduce_mod_char; decide⟩

private theorem prime_1894793 : Nat.Prime 1894793 := by
  refine primeOfLucasCertificate 1894793 3 [(2, 3), (239, 1), (991, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_239, by reduce_mod_char; decide⟩
  · exact ⟨prime_991, by reduce_mod_char; decide⟩

private theorem prime_1895249 : Nat.Prime 1895249 := by
  refine primeOfLucasCertificate 1895249 3 [(2, 4), (118453, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_118453, by reduce_mod_char; decide⟩

private theorem prime_1895693 : Nat.Prime 1895693 := by
  refine primeOfLucasCertificate 1895693 2 [(2, 2), (473923, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_473923, by reduce_mod_char; decide⟩

private theorem prime_1896151 : Nat.Prime 1896151 := by
  refine primeOfLucasCertificate 1896151 6 [(2, 1), (3, 1), (5, 2), (12641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_12641, by reduce_mod_char; decide⟩

private theorem prime_1896607 : Nat.Prime 1896607 := by
  refine primeOfLucasCertificate 1896607 6 [(2, 1), (3, 2), (105367, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_105367, by reduce_mod_char; decide⟩

private theorem prime_1897057 : Nat.Prime 1897057 := by
  refine primeOfLucasCertificate 1897057 11 [(2, 5), (3, 2), (7, 1), (941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_941, by reduce_mod_char; decide⟩

private theorem prime_1897517 : Nat.Prime 1897517 := by
  refine primeOfLucasCertificate 1897517 2 [(2, 2), (474379, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_474379, by reduce_mod_char; decide⟩

private theorem prime_1897969 : Nat.Prime 1897969 := by
  refine primeOfLucasCertificate 1897969 13 [(2, 4), (3, 1), (39541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_39541, by reduce_mod_char; decide⟩

private theorem prime_1898419 : Nat.Prime 1898419 := by
  refine primeOfLucasCertificate 1898419 2 [(2, 1), (3, 1), (316403, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_316403, by reduce_mod_char; decide⟩

private theorem prime_1898873 : Nat.Prime 1898873 := by
  refine primeOfLucasCertificate 1898873 3 [(2, 3), (97, 1), (2447, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_97, by reduce_mod_char; decide⟩
  · exact ⟨prime_2447, by reduce_mod_char; decide⟩

private theorem prime_1899323 : Nat.Prime 1899323 := by
  refine primeOfLucasCertificate 1899323 2 [(2, 1), (569, 1), (1669, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_569, by reduce_mod_char; decide⟩
  · exact ⟨prime_1669, by reduce_mod_char; decide⟩

private theorem prime_1899769 : Nat.Prime 1899769 := by
  refine primeOfLucasCertificate 1899769 29 [(2, 3), (3, 1), (13, 1), (6089, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_6089, by reduce_mod_char; decide⟩

private theorem prime_1900219 : Nat.Prime 1900219 := by
  refine primeOfLucasCertificate 1900219 3 [(2, 1), (3, 1), (316703, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_316703, by reduce_mod_char; decide⟩

private theorem prime_1900673 : Nat.Prime 1900673 := by
  refine primeOfLucasCertificate 1900673 3 [(2, 7), (31, 1), (479, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_479, by reduce_mod_char; decide⟩

private theorem prime_1901131 : Nat.Prime 1901131 := by
  refine primeOfLucasCertificate 1901131 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (823, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_823, by reduce_mod_char; decide⟩

private theorem prime_1901567 : Nat.Prime 1901567 := by
  refine primeOfLucasCertificate 1901567 5 [(2, 1), (950783, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_950783, by reduce_mod_char; decide⟩

private theorem prime_1902007 : Nat.Prime 1902007 := by
  refine primeOfLucasCertificate 1902007 3 [(2, 1), (3, 2), (105667, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_105667, by reduce_mod_char; decide⟩

private theorem prime_1902463 : Nat.Prime 1902463 := by
  refine primeOfLucasCertificate 1902463 3 [(2, 1), (3, 1), (317077, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_317077, by reduce_mod_char; decide⟩

private theorem prime_1902917 : Nat.Prime 1902917 := by
  refine primeOfLucasCertificate 1902917 2 [(2, 2), (475729, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_475729, by reduce_mod_char; decide⟩

private theorem prime_1903373 : Nat.Prime 1903373 := by
  refine primeOfLucasCertificate 1903373 2 [(2, 2), (113, 1), (4211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_4211, by reduce_mod_char; decide⟩

private theorem prime_1903817 : Nat.Prime 1903817 := by
  refine primeOfLucasCertificate 1903817 3 [(2, 3), (237977, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_237977, by reduce_mod_char; decide⟩

private theorem prime_1904267 : Nat.Prime 1904267 := by
  refine primeOfLucasCertificate 1904267 5 [(2, 1), (7, 1), (13, 1), (10463, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_10463, by reduce_mod_char; decide⟩

private theorem prime_1904719 : Nat.Prime 1904719 := by
  refine primeOfLucasCertificate 1904719 6 [(2, 1), (3, 1), (317453, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_317453, by reduce_mod_char; decide⟩

private theorem prime_1905179 : Nat.Prime 1905179 := by
  refine primeOfLucasCertificate 1905179 2 [(2, 1), (11, 1), (86599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_86599, by reduce_mod_char; decide⟩

private theorem prime_1905613 : Nat.Prime 1905613 := by
  refine primeOfLucasCertificate 1905613 2 [(2, 2), (3, 1), (379, 1), (419, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_379, by reduce_mod_char; decide⟩
  · exact ⟨prime_419, by reduce_mod_char; decide⟩

private theorem prime_1906063 : Nat.Prime 1906063 := by
  refine primeOfLucasCertificate 1906063 5 [(2, 1), (3, 1), (491, 1), (647, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩
  · exact ⟨prime_647, by reduce_mod_char; decide⟩

private theorem prime_1906523 : Nat.Prime 1906523 := by
  refine primeOfLucasCertificate 1906523 2 [(2, 1), (953261, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_953261, by reduce_mod_char; decide⟩

private theorem prime_1906969 : Nat.Prime 1906969 := by
  refine primeOfLucasCertificate 1906969 17 [(2, 3), (3, 1), (7, 1), (11351, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11351, by reduce_mod_char; decide⟩

private theorem prime_1907377 : Nat.Prime 1907377 := by
  refine primeOfLucasCertificate 1907377 5 [(2, 4), (3, 1), (79, 1), (503, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_503, by reduce_mod_char; decide⟩

private theorem prime_1907837 : Nat.Prime 1907837 := by
  refine primeOfLucasCertificate 1907837 2 [(2, 2), (7, 1), (61, 1), (1117, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_1117, by reduce_mod_char; decide⟩

private theorem prime_1908289 : Nat.Prime 1908289 := by
  refine primeOfLucasCertificate 1908289 13 [(2, 6), (3, 2), (3313, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_3313, by reduce_mod_char; decide⟩

private theorem prime_1908749 : Nat.Prime 1908749 := by
  refine primeOfLucasCertificate 1908749 2 [(2, 2), (139, 1), (3433, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩
  · exact ⟨prime_3433, by reduce_mod_char; decide⟩

private theorem prime_1909199 : Nat.Prime 1909199 := by
  refine primeOfLucasCertificate 1909199 13 [(2, 1), (954599, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_954599, by reduce_mod_char; decide⟩

private theorem prime_1909651 : Nat.Prime 1909651 := by
  refine primeOfLucasCertificate 1909651 2 [(2, 1), (3, 1), (5, 2), (29, 1), (439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩

private theorem prime_1910107 : Nat.Prime 1910107 := by
  refine primeOfLucasCertificate 1910107 2 [(2, 1), (3, 2), (11, 2), (877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_877, by reduce_mod_char; decide⟩

private theorem prime_1910567 : Nat.Prime 1910567 := by
  refine primeOfLucasCertificate 1910567 5 [(2, 1), (7, 1), (239, 1), (571, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_239, by reduce_mod_char; decide⟩
  · exact ⟨prime_571, by reduce_mod_char; decide⟩

private theorem prime_1911017 : Nat.Prime 1911017 := by
  refine primeOfLucasCertificate 1911017 3 [(2, 3), (238877, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_238877, by reduce_mod_char; decide⟩

private theorem prime_1911467 : Nat.Prime 1911467 := by
  refine primeOfLucasCertificate 1911467 2 [(2, 1), (617, 1), (1549, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_617, by reduce_mod_char; decide⟩
  · exact ⟨prime_1549, by reduce_mod_char; decide⟩

private theorem prime_1911919 : Nat.Prime 1911919 := by
  refine primeOfLucasCertificate 1911919 3 [(2, 1), (3, 1), (318653, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_318653, by reduce_mod_char; decide⟩

private theorem prime_1912373 : Nat.Prime 1912373 := by
  refine primeOfLucasCertificate 1912373 3 [(2, 2), (7, 2), (11, 1), (887, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_887, by reduce_mod_char; decide⟩

private theorem prime_1912831 : Nat.Prime 1912831 := by
  refine primeOfLucasCertificate 1912831 3 [(2, 1), (3, 1), (5, 1), (63761, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_63761, by reduce_mod_char; decide⟩

private theorem prime_1913293 : Nat.Prime 1913293 := by
  refine primeOfLucasCertificate 1913293 2 [(2, 2), (3, 2), (53147, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53147, by reduce_mod_char; decide⟩

private theorem prime_1913749 : Nat.Prime 1913749 := by
  refine primeOfLucasCertificate 1913749 2 [(2, 2), (3, 1), (101, 1), (1579, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_1579, by reduce_mod_char; decide⟩

private theorem prime_1914197 : Nat.Prime 1914197 := by
  refine primeOfLucasCertificate 1914197 2 [(2, 2), (59, 1), (8111, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_8111, by reduce_mod_char; decide⟩

private theorem prime_1914641 : Nat.Prime 1914641 := by
  refine primeOfLucasCertificate 1914641 6 [(2, 4), (5, 1), (7, 1), (13, 1), (263, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_263, by reduce_mod_char; decide⟩

private theorem prime_1915103 : Nat.Prime 1915103 := by
  refine primeOfLucasCertificate 1915103 5 [(2, 1), (7, 1), (29, 1), (53, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_1915531 : Nat.Prime 1915531 := by
  refine primeOfLucasCertificate 1915531 2 [(2, 1), (3, 1), (5, 1), (67, 1), (953, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_953, by reduce_mod_char; decide⟩

private theorem prime_1915993 : Nat.Prime 1915993 := by
  refine primeOfLucasCertificate 1915993 5 [(2, 3), (3, 2), (13, 1), (23, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_1916443 : Nat.Prime 1916443 := by
  refine primeOfLucasCertificate 1916443 2 [(2, 1), (3, 2), (11, 1), (9679, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_9679, by reduce_mod_char; decide⟩

private theorem prime_1916881 : Nat.Prime 1916881 := by
  refine primeOfLucasCertificate 1916881 13 [(2, 4), (3, 1), (5, 1), (7, 2), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_1917343 : Nat.Prime 1917343 := by
  refine primeOfLucasCertificate 1917343 3 [(2, 1), (3, 2), (7, 1), (15217, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_15217, by reduce_mod_char; decide⟩

private theorem prime_1917793 : Nat.Prime 1917793 := by
  refine primeOfLucasCertificate 1917793 10 [(2, 5), (3, 2), (6659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_6659, by reduce_mod_char; decide⟩

private theorem prime_1918247 : Nat.Prime 1918247 := by
  refine primeOfLucasCertificate 1918247 5 [(2, 1), (11, 1), (17, 1), (23, 1), (223, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_223, by reduce_mod_char; decide⟩

private theorem prime_1918687 : Nat.Prime 1918687 := by
  refine primeOfLucasCertificate 1918687 3 [(2, 1), (3, 1), (7, 1), (11, 1), (4153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_4153, by reduce_mod_char; decide⟩

private theorem prime_1919149 : Nat.Prime 1919149 := by
  refine primeOfLucasCertificate 1919149 2 [(2, 2), (3, 1), (7, 1), (11, 1), (31, 1), (67, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩

private theorem prime_1919591 : Nat.Prime 1919591 := by
  refine primeOfLucasCertificate 1919591 7 [(2, 1), (5, 1), (139, 1), (1381, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩
  · exact ⟨prime_1381, by reduce_mod_char; decide⟩

private theorem prime_1920049 : Nat.Prime 1920049 := by
  refine primeOfLucasCertificate 1920049 7 [(2, 4), (3, 1), (13, 1), (17, 1), (181, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩

private theorem prime_1920497 : Nat.Prime 1920497 := by
  refine primeOfLucasCertificate 1920497 3 [(2, 4), (29, 1), (4139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_4139, by reduce_mod_char; decide⟩

private theorem prime_1920959 : Nat.Prime 1920959 := by
  refine primeOfLucasCertificate 1920959 17 [(2, 1), (13, 1), (73883, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_73883, by reduce_mod_char; decide⟩

private theorem prime_1921417 : Nat.Prime 1921417 := by
  refine primeOfLucasCertificate 1921417 10 [(2, 3), (3, 1), (7, 1), (11437, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11437, by reduce_mod_char; decide⟩

private theorem prime_1921879 : Nat.Prime 1921879 := by
  refine primeOfLucasCertificate 1921879 6 [(2, 1), (3, 2), (7, 2), (2179, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_2179, by reduce_mod_char; decide⟩

private theorem prime_1922339 : Nat.Prime 1922339 := by
  refine primeOfLucasCertificate 1922339 2 [(2, 1), (11, 1), (59, 1), (1481, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_1481, by reduce_mod_char; decide⟩

private theorem prime_1922783 : Nat.Prime 1922783 := by
  refine primeOfLucasCertificate 1922783 5 [(2, 1), (821, 1), (1171, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_821, by reduce_mod_char; decide⟩
  · exact ⟨prime_1171, by reduce_mod_char; decide⟩

private theorem prime_1923221 : Nat.Prime 1923221 := by
  refine primeOfLucasCertificate 1923221 2 [(2, 2), (5, 1), (13, 2), (569, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_569, by reduce_mod_char; decide⟩

private theorem prime_1923683 : Nat.Prime 1923683 := by
  refine primeOfLucasCertificate 1923683 2 [(2, 1), (961841, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_961841, by reduce_mod_char; decide⟩

private theorem prime_1924141 : Nat.Prime 1924141 := by
  refine primeOfLucasCertificate 1924141 2 [(2, 2), (3, 1), (5, 1), (32069, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_32069, by reduce_mod_char; decide⟩

private theorem prime_1924579 : Nat.Prime 1924579 := by
  refine primeOfLucasCertificate 1924579 3 [(2, 1), (3, 2), (106921, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_106921, by reduce_mod_char; decide⟩

private theorem prime_1925041 : Nat.Prime 1925041 := by
  refine primeOfLucasCertificate 1925041 14 [(2, 4), (3, 1), (5, 1), (13, 1), (617, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_617, by reduce_mod_char; decide⟩

private theorem prime_1925501 : Nat.Prime 1925501 := by
  refine primeOfLucasCertificate 1925501 2 [(2, 2), (5, 3), (3851, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3851, by reduce_mod_char; decide⟩

private theorem prime_1925933 : Nat.Prime 1925933 := by
  refine primeOfLucasCertificate 1925933 2 [(2, 2), (83, 1), (5801, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_5801, by reduce_mod_char; decide⟩

private theorem prime_1926377 : Nat.Prime 1926377 := by
  refine primeOfLucasCertificate 1926377 3 [(2, 3), (240797, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_240797, by reduce_mod_char; decide⟩

private theorem prime_1926839 : Nat.Prime 1926839 := by
  refine primeOfLucasCertificate 1926839 13 [(2, 1), (963419, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_963419, by reduce_mod_char; decide⟩

private theorem prime_1927297 : Nat.Prime 1927297 := by
  refine primeOfLucasCertificate 1927297 31 [(2, 7), (3, 2), (7, 1), (239, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_239, by reduce_mod_char; decide⟩

private theorem prime_1927753 : Nat.Prime 1927753 := by
  refine primeOfLucasCertificate 1927753 5 [(2, 3), (3, 1), (47, 1), (1709, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_1709, by reduce_mod_char; decide⟩

private theorem prime_1928207 : Nat.Prime 1928207 := by
  refine primeOfLucasCertificate 1928207 5 [(2, 1), (7, 1), (43, 1), (3203, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_3203, by reduce_mod_char; decide⟩

private theorem prime_1928659 : Nat.Prime 1928659 := by
  refine primeOfLucasCertificate 1928659 2 [(2, 1), (3, 1), (321443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_321443, by reduce_mod_char; decide⟩

private theorem prime_1929121 : Nat.Prime 1929121 := by
  refine primeOfLucasCertificate 1929121 7 [(2, 5), (3, 1), (5, 1), (4019, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_4019, by reduce_mod_char; decide⟩

private theorem prime_1929581 : Nat.Prime 1929581 := by
  refine primeOfLucasCertificate 1929581 2 [(2, 2), (5, 1), (96479, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_96479, by reduce_mod_char; decide⟩

private theorem prime_1930043 : Nat.Prime 1930043 := by
  refine primeOfLucasCertificate 1930043 2 [(2, 1), (619, 1), (1559, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_619, by reduce_mod_char; decide⟩
  · exact ⟨prime_1559, by reduce_mod_char; decide⟩

private theorem prime_1930493 : Nat.Prime 1930493 := by
  refine primeOfLucasCertificate 1930493 2 [(2, 2), (113, 1), (4271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_4271, by reduce_mod_char; decide⟩

private theorem prime_1930939 : Nat.Prime 1930939 := by
  refine primeOfLucasCertificate 1930939 2 [(2, 1), (3, 1), (321823, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_321823, by reduce_mod_char; decide⟩

private theorem prime_1931399 : Nat.Prime 1931399 := by
  refine primeOfLucasCertificate 1931399 7 [(2, 1), (7, 1), (137957, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_137957, by reduce_mod_char; decide⟩

private theorem prime_1931851 : Nat.Prime 1931851 := by
  refine primeOfLucasCertificate 1931851 2 [(2, 1), (3, 6), (5, 2), (53, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩

private theorem prime_1932283 : Nat.Prime 1932283 := by
  refine primeOfLucasCertificate 1932283 2 [(2, 1), (3, 3), (11, 1), (3253, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_3253, by reduce_mod_char; decide⟩

private theorem prime_1932739 : Nat.Prime 1932739 := by
  refine primeOfLucasCertificate 1932739 2 [(2, 1), (3, 1), (83, 1), (3881, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_3881, by reduce_mod_char; decide⟩

private theorem prime_1933199 : Nat.Prime 1933199 := by
  refine primeOfLucasCertificate 1933199 7 [(2, 1), (29, 1), (33331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_33331, by reduce_mod_char; decide⟩

private theorem prime_1933663 : Nat.Prime 1933663 := by
  refine primeOfLucasCertificate 1933663 3 [(2, 1), (3, 1), (29, 1), (11113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_11113, by reduce_mod_char; decide⟩

private theorem prime_1934117 : Nat.Prime 1934117 := by
  refine primeOfLucasCertificate 1934117 2 [(2, 2), (23, 1), (21023, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_21023, by reduce_mod_char; decide⟩

private theorem prime_1934579 : Nat.Prime 1934579 := by
  refine primeOfLucasCertificate 1934579 2 [(2, 1), (967289, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_967289, by reduce_mod_char; decide⟩

private theorem prime_1935007 : Nat.Prime 1935007 := by
  refine primeOfLucasCertificate 1935007 6 [(2, 1), (3, 1), (322501, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_322501, by reduce_mod_char; decide⟩

private theorem prime_1935443 : Nat.Prime 1935443 := by
  refine primeOfLucasCertificate 1935443 2 [(2, 1), (967721, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_967721, by reduce_mod_char; decide⟩

private theorem prime_1935907 : Nat.Prime 1935907 := by
  refine primeOfLucasCertificate 1935907 2 [(2, 1), (3, 1), (7, 1), (46093, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_46093, by reduce_mod_char; decide⟩

private theorem prime_1936357 : Nat.Prime 1936357 := by
  refine primeOfLucasCertificate 1936357 5 [(2, 2), (3, 1), (161363, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_161363, by reduce_mod_char; decide⟩

private theorem prime_1936819 : Nat.Prime 1936819 := by
  refine primeOfLucasCertificate 1936819 2 [(2, 1), (3, 3), (13, 1), (31, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

private theorem prime_1937261 : Nat.Prime 1937261 := by
  refine primeOfLucasCertificate 1937261 2 [(2, 2), (5, 1), (13, 1), (7451, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_7451, by reduce_mod_char; decide⟩

private theorem prime_1937723 : Nat.Prime 1937723 := by
  refine primeOfLucasCertificate 1937723 2 [(2, 1), (29, 1), (33409, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_33409, by reduce_mod_char; decide⟩

private theorem prime_1938179 : Nat.Prime 1938179 := by
  refine primeOfLucasCertificate 1938179 2 [(2, 1), (11, 2), (8009, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_8009, by reduce_mod_char; decide⟩

private theorem prime_1938637 : Nat.Prime 1938637 := by
  refine primeOfLucasCertificate 1938637 2 [(2, 2), (3, 2), (7, 3), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_1939097 : Nat.Prime 1939097 := by
  refine primeOfLucasCertificate 1939097 3 [(2, 3), (37, 1), (6551, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_6551, by reduce_mod_char; decide⟩

private theorem prime_1939559 : Nat.Prime 1939559 := by
  refine primeOfLucasCertificate 1939559 13 [(2, 1), (19, 1), (43, 1), (1187, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_1187, by reduce_mod_char; decide⟩

private theorem prime_1939999 : Nat.Prime 1939999 := by
  refine primeOfLucasCertificate 1939999 15 [(2, 1), (3, 1), (323333, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_323333, by reduce_mod_char; decide⟩

private theorem prime_1940459 : Nat.Prime 1940459 := by
  refine primeOfLucasCertificate 1940459 2 [(2, 1), (13, 2), (5741, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_5741, by reduce_mod_char; decide⟩

private theorem prime_1940903 : Nat.Prime 1940903 := by
  refine primeOfLucasCertificate 1940903 5 [(2, 1), (271, 1), (3581, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_271, by reduce_mod_char; decide⟩
  · exact ⟨prime_3581, by reduce_mod_char; decide⟩

private theorem prime_1941367 : Nat.Prime 1941367 := by
  refine primeOfLucasCertificate 1941367 3 [(2, 1), (3, 1), (7, 1), (17, 1), (2719, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_2719, by reduce_mod_char; decide⟩

private theorem prime_1941827 : Nat.Prime 1941827 := by
  refine primeOfLucasCertificate 1941827 2 [(2, 1), (101, 1), (9613, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩
  · exact ⟨prime_9613, by reduce_mod_char; decide⟩

private theorem prime_1942273 : Nat.Prime 1942273 := by
  refine primeOfLucasCertificate 1942273 13 [(2, 8), (3, 3), (281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩

private theorem prime_1942729 : Nat.Prime 1942729 := by
  refine primeOfLucasCertificate 1942729 7 [(2, 3), (3, 1), (61, 1), (1327, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_1327, by reduce_mod_char; decide⟩

private theorem prime_1943171 : Nat.Prime 1943171 := by
  refine primeOfLucasCertificate 1943171 6 [(2, 1), (5, 1), (43, 1), (4519, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_4519, by reduce_mod_char; decide⟩

private theorem prime_1943629 : Nat.Prime 1943629 := by
  refine primeOfLucasCertificate 1943629 10 [(2, 2), (3, 1), (161969, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_161969, by reduce_mod_char; decide⟩

private theorem prime_1944079 : Nat.Prime 1944079 := by
  refine primeOfLucasCertificate 1944079 3 [(2, 1), (3, 1), (457, 1), (709, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_457, by reduce_mod_char; decide⟩
  · exact ⟨prime_709, by reduce_mod_char; decide⟩

private theorem prime_1944539 : Nat.Prime 1944539 := by
  refine primeOfLucasCertificate 1944539 2 [(2, 1), (307, 1), (3167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_307, by reduce_mod_char; decide⟩
  · exact ⟨prime_3167, by reduce_mod_char; decide⟩

private theorem prime_1945003 : Nat.Prime 1945003 := by
  refine primeOfLucasCertificate 1945003 2 [(2, 1), (3, 1), (31, 1), (10457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_10457, by reduce_mod_char; decide⟩

private theorem prime_1945457 : Nat.Prime 1945457 := by
  refine primeOfLucasCertificate 1945457 3 [(2, 4), (121591, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_121591, by reduce_mod_char; decide⟩

private theorem prime_1945919 : Nat.Prime 1945919 := by
  refine primeOfLucasCertificate 1945919 17 [(2, 1), (13, 1), (74843, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_74843, by reduce_mod_char; decide⟩

private theorem prime_1946377 : Nat.Prime 1946377 := by
  refine primeOfLucasCertificate 1946377 5 [(2, 3), (3, 3), (9011, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_9011, by reduce_mod_char; decide⟩

private theorem prime_1946839 : Nat.Prime 1946839 := by
  refine primeOfLucasCertificate 1946839 3 [(2, 1), (3, 1), (324473, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_324473, by reduce_mod_char; decide⟩

private theorem prime_1947287 : Nat.Prime 1947287 := by
  refine primeOfLucasCertificate 1947287 5 [(2, 1), (11, 1), (88513, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_88513, by reduce_mod_char; decide⟩

private theorem prime_1947733 : Nat.Prime 1947733 := by
  refine primeOfLucasCertificate 1947733 2 [(2, 2), (3, 1), (23, 1), (7057, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_7057, by reduce_mod_char; decide⟩

private theorem prime_1948187 : Nat.Prime 1948187 := by
  refine primeOfLucasCertificate 1948187 2 [(2, 1), (461, 1), (2113, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_461, by reduce_mod_char; decide⟩
  · exact ⟨prime_2113, by reduce_mod_char; decide⟩

private theorem prime_1948649 : Nat.Prime 1948649 := by
  refine primeOfLucasCertificate 1948649 3 [(2, 3), (13, 1), (41, 1), (457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_457, by reduce_mod_char; decide⟩

private theorem prime_1949113 : Nat.Prime 1949113 := by
  refine primeOfLucasCertificate 1949113 5 [(2, 3), (3, 2), (11, 1), (23, 1), (107, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_107, by reduce_mod_char; decide⟩

private theorem prime_1949579 : Nat.Prime 1949579 := by
  refine primeOfLucasCertificate 1949579 2 [(2, 1), (281, 1), (3469, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_281, by reduce_mod_char; decide⟩
  · exact ⟨prime_3469, by reduce_mod_char; decide⟩

private theorem prime_1950043 : Nat.Prime 1950043 := by
  refine primeOfLucasCertificate 1950043 2 [(2, 1), (3, 1), (41, 1), (7927, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41, by reduce_mod_char; decide⟩
  · exact ⟨prime_7927, by reduce_mod_char; decide⟩

private theorem prime_1950463 : Nat.Prime 1950463 := by
  refine primeOfLucasCertificate 1950463 5 [(2, 1), (3, 2), (108359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_108359, by reduce_mod_char; decide⟩

private theorem prime_1950919 : Nat.Prime 1950919 := by
  refine primeOfLucasCertificate 1950919 3 [(2, 1), (3, 1), (325153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_325153, by reduce_mod_char; decide⟩

private theorem prime_1951321 : Nat.Prime 1951321 := by
  refine primeOfLucasCertificate 1951321 17 [(2, 3), (3, 1), (5, 1), (7, 1), (23, 1), (101, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_101, by reduce_mod_char; decide⟩

private theorem prime_1951783 : Nat.Prime 1951783 := by
  refine primeOfLucasCertificate 1951783 7 [(2, 1), (3, 1), (7, 1), (46471, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_46471, by reduce_mod_char; decide⟩

private theorem prime_1952227 : Nat.Prime 1952227 := by
  refine primeOfLucasCertificate 1952227 2 [(2, 1), (3, 2), (108457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_108457, by reduce_mod_char; decide⟩

private theorem prime_1952693 : Nat.Prime 1952693 := by
  refine primeOfLucasCertificate 1952693 2 [(2, 2), (7, 1), (69739, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_69739, by reduce_mod_char; decide⟩

private theorem prime_1953157 : Nat.Prime 1953157 := by
  refine primeOfLucasCertificate 1953157 7 [(2, 2), (3, 1), (37, 1), (53, 1), (83, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩

private theorem prime_1953617 : Nat.Prime 1953617 := by
  refine primeOfLucasCertificate 1953617 3 [(2, 4), (7, 1), (17443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17443, by reduce_mod_char; decide⟩

private theorem prime_1954033 : Nat.Prime 1954033 := by
  refine primeOfLucasCertificate 1954033 5 [(2, 4), (3, 1), (40709, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_40709, by reduce_mod_char; decide⟩

private theorem prime_1954489 : Nat.Prime 1954489 := by
  refine primeOfLucasCertificate 1954489 14 [(2, 3), (3, 1), (31, 1), (37, 1), (71, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_71, by reduce_mod_char; decide⟩

private theorem prime_1954951 : Nat.Prime 1954951 := by
  refine primeOfLucasCertificate 1954951 6 [(2, 1), (3, 1), (5, 2), (13033, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13033, by reduce_mod_char; decide⟩

private theorem prime_1955417 : Nat.Prime 1955417 := by
  refine primeOfLucasCertificate 1955417 3 [(2, 3), (61, 1), (4007, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_4007, by reduce_mod_char; decide⟩

private theorem prime_1955873 : Nat.Prime 1955873 := by
  refine primeOfLucasCertificate 1955873 3 [(2, 5), (61121, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61121, by reduce_mod_char; decide⟩

private theorem prime_1956337 : Nat.Prime 1956337 := by
  refine primeOfLucasCertificate 1956337 5 [(2, 4), (3, 1), (53, 1), (769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_769, by reduce_mod_char; decide⟩

private theorem prime_1956793 : Nat.Prime 1956793 := by
  refine primeOfLucasCertificate 1956793 5 [(2, 3), (3, 1), (81533, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_81533, by reduce_mod_char; decide⟩

private theorem prime_1957243 : Nat.Prime 1957243 := by
  refine primeOfLucasCertificate 1957243 2 [(2, 1), (3, 1), (7, 1), (46601, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_46601, by reduce_mod_char; decide⟩

private theorem prime_1957693 : Nat.Prime 1957693 := by
  refine primeOfLucasCertificate 1957693 5 [(2, 2), (3, 1), (11, 1), (14831, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_14831, by reduce_mod_char; decide⟩

private theorem prime_1958137 : Nat.Prime 1958137 := by
  refine primeOfLucasCertificate 1958137 5 [(2, 3), (3, 1), (83, 1), (983, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_983, by reduce_mod_char; decide⟩

private theorem prime_1958603 : Nat.Prime 1958603 := by
  refine primeOfLucasCertificate 1958603 2 [(2, 1), (29, 1), (33769, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_33769, by reduce_mod_char; decide⟩

private theorem prime_1959053 : Nat.Prime 1959053 := by
  refine primeOfLucasCertificate 1959053 2 [(2, 2), (19, 1), (149, 1), (173, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_149, by reduce_mod_char; decide⟩
  · exact ⟨prime_173, by reduce_mod_char; decide⟩

private theorem prime_1959487 : Nat.Prime 1959487 := by
  refine primeOfLucasCertificate 1959487 19 [(2, 1), (3, 1), (326581, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_326581, by reduce_mod_char; decide⟩

private theorem prime_1959949 : Nat.Prime 1959949 := by
  refine primeOfLucasCertificate 1959949 2 [(2, 2), (3, 2), (54443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_54443, by reduce_mod_char; decide⟩

private theorem prime_1960397 : Nat.Prime 1960397 := by
  refine primeOfLucasCertificate 1960397 2 [(2, 2), (257, 1), (1907, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_257, by reduce_mod_char; decide⟩
  · exact ⟨prime_1907, by reduce_mod_char; decide⟩

private theorem prime_1960837 : Nat.Prime 1960837 := by
  refine primeOfLucasCertificate 1960837 2 [(2, 2), (3, 1), (163403, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_163403, by reduce_mod_char; decide⟩

private theorem prime_1961257 : Nat.Prime 1961257 := by
  refine primeOfLucasCertificate 1961257 5 [(2, 3), (3, 1), (11, 1), (17, 1), (19, 1), (23, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩

private theorem prime_1961683 : Nat.Prime 1961683 := by
  refine primeOfLucasCertificate 1961683 2 [(2, 1), (3, 1), (326947, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_326947, by reduce_mod_char; decide⟩

private theorem prime_1962139 : Nat.Prime 1962139 := by
  refine primeOfLucasCertificate 1962139 2 [(2, 1), (3, 1), (327023, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_327023, by reduce_mod_char; decide⟩

private theorem prime_1962593 : Nat.Prime 1962593 := by
  refine primeOfLucasCertificate 1962593 3 [(2, 5), (61331, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_61331, by reduce_mod_char; decide⟩

private theorem prime_1963057 : Nat.Prime 1963057 := by
  refine primeOfLucasCertificate 1963057 5 [(2, 4), (3, 1), (40897, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_40897, by reduce_mod_char; decide⟩

private theorem prime_1963513 : Nat.Prime 1963513 := by
  refine primeOfLucasCertificate 1963513 5 [(2, 3), (3, 2), (27271, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_27271, by reduce_mod_char; decide⟩

private theorem prime_1963981 : Nat.Prime 1963981 := by
  refine primeOfLucasCertificate 1963981 2 [(2, 2), (3, 3), (5, 1), (3637, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3637, by reduce_mod_char; decide⟩

private theorem prime_1964447 : Nat.Prime 1964447 := by
  refine primeOfLucasCertificate 1964447 5 [(2, 1), (11, 1), (89293, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_89293, by reduce_mod_char; decide⟩

private theorem prime_1964899 : Nat.Prime 1964899 := by
  refine primeOfLucasCertificate 1964899 3 [(2, 1), (3, 5), (13, 1), (311, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_311, by reduce_mod_char; decide⟩

private theorem prime_1965347 : Nat.Prime 1965347 := by
  refine primeOfLucasCertificate 1965347 2 [(2, 1), (53, 1), (18541, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_18541, by reduce_mod_char; decide⟩

private theorem prime_1965781 : Nat.Prime 1965781 := by
  refine primeOfLucasCertificate 1965781 2 [(2, 2), (3, 2), (5, 1), (67, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_67, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_1966241 : Nat.Prime 1966241 := by
  refine primeOfLucasCertificate 1966241 3 [(2, 5), (5, 1), (12289, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_12289, by reduce_mod_char; decide⟩

private theorem prime_1966697 : Nat.Prime 1966697 := by
  refine primeOfLucasCertificate 1966697 3 [(2, 3), (17, 1), (14461, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_14461, by reduce_mod_char; decide⟩

private theorem prime_1967149 : Nat.Prime 1967149 := by
  refine primeOfLucasCertificate 1967149 2 [(2, 2), (3, 2), (53, 1), (1031, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_1031, by reduce_mod_char; decide⟩

private theorem prime_1967599 : Nat.Prime 1967599 := by
  refine primeOfLucasCertificate 1967599 3 [(2, 1), (3, 3), (83, 1), (439, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_439, by reduce_mod_char; decide⟩

private theorem prime_1968061 : Nat.Prime 1968061 := by
  refine primeOfLucasCertificate 1968061 2 [(2, 2), (3, 1), (5, 1), (32801, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_32801, by reduce_mod_char; decide⟩

private theorem prime_1968521 : Nat.Prime 1968521 := by
  refine primeOfLucasCertificate 1968521 3 [(2, 3), (5, 1), (29, 1), (1697, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_1697, by reduce_mod_char; decide⟩

private theorem prime_1968983 : Nat.Prime 1968983 := by
  refine primeOfLucasCertificate 1968983 5 [(2, 1), (984491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_984491, by reduce_mod_char; decide⟩

private theorem prime_1969447 : Nat.Prime 1969447 := by
  refine primeOfLucasCertificate 1969447 3 [(2, 1), (3, 1), (61, 1), (5381, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_5381, by reduce_mod_char; decide⟩

private theorem prime_1969907 : Nat.Prime 1969907 := by
  refine primeOfLucasCertificate 1969907 2 [(2, 1), (227, 1), (4339, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩
  · exact ⟨prime_4339, by reduce_mod_char; decide⟩

private theorem prime_1970369 : Nat.Prime 1970369 := by
  refine primeOfLucasCertificate 1970369 3 [(2, 6), (17, 1), (1811, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1811, by reduce_mod_char; decide⟩

private theorem prime_1970809 : Nat.Prime 1970809 := by
  refine primeOfLucasCertificate 1970809 19 [(2, 3), (3, 1), (7, 1), (11731, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_11731, by reduce_mod_char; decide⟩

private theorem prime_1971253 : Nat.Prime 1971253 := by
  refine primeOfLucasCertificate 1971253 5 [(2, 2), (3, 2), (17, 1), (3221, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3221, by reduce_mod_char; decide⟩

private theorem prime_1971709 : Nat.Prime 1971709 := by
  refine primeOfLucasCertificate 1971709 2 [(2, 2), (3, 1), (164309, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_164309, by reduce_mod_char; decide⟩

private theorem prime_1972177 : Nat.Prime 1972177 := by
  refine primeOfLucasCertificate 1972177 10 [(2, 4), (3, 1), (181, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_181, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_1972643 : Nat.Prime 1972643 := by
  refine primeOfLucasCertificate 1972643 2 [(2, 1), (7, 2), (20129, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_20129, by reduce_mod_char; decide⟩

private theorem prime_1973087 : Nat.Prime 1973087 := by
  refine primeOfLucasCertificate 1973087 5 [(2, 1), (986543, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_986543, by reduce_mod_char; decide⟩

private theorem prime_1973539 : Nat.Prime 1973539 := by
  refine primeOfLucasCertificate 1973539 7 [(2, 1), (3, 3), (7, 1), (23, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_1973999 : Nat.Prime 1973999 := by
  refine primeOfLucasCertificate 1973999 11 [(2, 1), (13, 1), (23, 1), (3301, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_3301, by reduce_mod_char; decide⟩

private theorem prime_1974457 : Nat.Prime 1974457 := by
  refine primeOfLucasCertificate 1974457 15 [(2, 3), (3, 4), (11, 1), (277, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_277, by reduce_mod_char; decide⟩

private theorem prime_1974923 : Nat.Prime 1974923 := by
  refine primeOfLucasCertificate 1974923 2 [(2, 1), (103, 1), (9587, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_9587, by reduce_mod_char; decide⟩

private theorem prime_1975387 : Nat.Prime 1975387 := by
  refine primeOfLucasCertificate 1975387 3 [(2, 1), (3, 1), (7, 2), (6719, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_6719, by reduce_mod_char; decide⟩

private theorem prime_1975823 : Nat.Prime 1975823 := by
  refine primeOfLucasCertificate 1975823 5 [(2, 1), (987911, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_987911, by reduce_mod_char; decide⟩

private theorem prime_1976243 : Nat.Prime 1976243 := by
  refine primeOfLucasCertificate 1976243 2 [(2, 1), (857, 1), (1153, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_857, by reduce_mod_char; decide⟩
  · exact ⟨prime_1153, by reduce_mod_char; decide⟩

private theorem prime_1976707 : Nat.Prime 1976707 := by
  refine primeOfLucasCertificate 1976707 2 [(2, 1), (3, 2), (193, 1), (569, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩
  · exact ⟨prime_569, by reduce_mod_char; decide⟩

private theorem prime_1977163 : Nat.Prime 1977163 := by
  refine primeOfLucasCertificate 1977163 2 [(2, 1), (3, 1), (11, 1), (29, 1), (1033, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_1033, by reduce_mod_char; decide⟩

private theorem prime_1977631 : Nat.Prime 1977631 := by
  refine primeOfLucasCertificate 1977631 13 [(2, 1), (3, 1), (5, 1), (65921, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_65921, by reduce_mod_char; decide⟩

private theorem prime_1978091 : Nat.Prime 1978091 := by
  refine primeOfLucasCertificate 1978091 6 [(2, 1), (5, 1), (19, 1), (29, 1), (359, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_359, by reduce_mod_char; decide⟩

private theorem prime_1978541 : Nat.Prime 1978541 := by
  refine primeOfLucasCertificate 1978541 2 [(2, 2), (5, 1), (98927, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_98927, by reduce_mod_char; decide⟩

private theorem prime_1978997 : Nat.Prime 1978997 := by
  refine primeOfLucasCertificate 1978997 2 [(2, 2), (494749, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_494749, by reduce_mod_char; decide⟩

private theorem prime_1979441 : Nat.Prime 1979441 := by
  refine primeOfLucasCertificate 1979441 3 [(2, 4), (5, 1), (109, 1), (227, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_109, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩

private theorem prime_1979899 : Nat.Prime 1979899 := by
  refine primeOfLucasCertificate 1979899 2 [(2, 1), (3, 1), (79, 1), (4177, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩
  · exact ⟨prime_4177, by reduce_mod_char; decide⟩

private theorem prime_1980367 : Nat.Prime 1980367 := by
  refine primeOfLucasCertificate 1980367 3 [(2, 1), (3, 1), (330061, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_330061, by reduce_mod_char; decide⟩

private theorem prime_1980821 : Nat.Prime 1980821 := by
  refine primeOfLucasCertificate 1980821 2 [(2, 2), (5, 1), (99041, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_99041, by reduce_mod_char; decide⟩

private theorem prime_1981277 : Nat.Prime 1981277 := by
  refine primeOfLucasCertificate 1981277 2 [(2, 2), (11, 1), (37, 1), (1217, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_1217, by reduce_mod_char; decide⟩

private theorem prime_1981739 : Nat.Prime 1981739 := by
  refine primeOfLucasCertificate 1981739 2 [(2, 1), (11, 2), (19, 1), (431, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_431, by reduce_mod_char; decide⟩

private theorem prime_1982207 : Nat.Prime 1982207 := by
  refine primeOfLucasCertificate 1982207 5 [(2, 1), (83, 1), (11941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_11941, by reduce_mod_char; decide⟩

private theorem prime_1982671 : Nat.Prime 1982671 := by
  refine primeOfLucasCertificate 1982671 3 [(2, 1), (3, 1), (5, 1), (66089, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_66089, by reduce_mod_char; decide⟩

private theorem prime_1983109 : Nat.Prime 1983109 := by
  refine primeOfLucasCertificate 1983109 2 [(2, 2), (3, 1), (59, 1), (2801, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_2801, by reduce_mod_char; decide⟩

private theorem prime_1983563 : Nat.Prime 1983563 := by
  refine primeOfLucasCertificate 1983563 2 [(2, 1), (7, 1), (19, 1), (7457, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_7457, by reduce_mod_char; decide⟩

private theorem prime_1984013 : Nat.Prime 1984013 := by
  refine primeOfLucasCertificate 1984013 2 [(2, 2), (563, 1), (881, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_563, by reduce_mod_char; decide⟩
  · exact ⟨prime_881, by reduce_mod_char; decide⟩

private theorem prime_1984471 : Nat.Prime 1984471 := by
  refine primeOfLucasCertificate 1984471 11 [(2, 1), (3, 1), (5, 1), (29, 1), (2281, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_2281, by reduce_mod_char; decide⟩

private theorem prime_1984921 : Nat.Prime 1984921 := by
  refine primeOfLucasCertificate 1984921 19 [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1), (139, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_139, by reduce_mod_char; decide⟩

private theorem prime_1985377 : Nat.Prime 1985377 := by
  refine primeOfLucasCertificate 1985377 10 [(2, 5), (3, 1), (20681, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_20681, by reduce_mod_char; decide⟩

private theorem prime_1985803 : Nat.Prime 1985803 := by
  refine primeOfLucasCertificate 1985803 7 [(2, 1), (3, 1), (7, 1), (13, 1), (3637, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_3637, by reduce_mod_char; decide⟩

private theorem prime_1986253 : Nat.Prime 1986253 := by
  refine primeOfLucasCertificate 1986253 5 [(2, 2), (3, 1), (103, 1), (1607, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_1607, by reduce_mod_char; decide⟩

private theorem prime_1986713 : Nat.Prime 1986713 := by
  refine primeOfLucasCertificate 1986713 3 [(2, 3), (7, 1), (13, 1), (2729, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_2729, by reduce_mod_char; decide⟩

private theorem prime_1987157 : Nat.Prime 1987157 := by
  refine primeOfLucasCertificate 1987157 2 [(2, 2), (496789, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_496789, by reduce_mod_char; decide⟩

private theorem prime_1987621 : Nat.Prime 1987621 := by
  refine primeOfLucasCertificate 1987621 7 [(2, 2), (3, 1), (5, 1), (157, 1), (211, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩

private theorem prime_1988089 : Nat.Prime 1988089 := by
  refine primeOfLucasCertificate 1988089 7 [(2, 3), (3, 1), (82837, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_82837, by reduce_mod_char; decide⟩

private theorem prime_1988551 : Nat.Prime 1988551 := by
  refine primeOfLucasCertificate 1988551 3 [(2, 1), (3, 4), (5, 2), (491, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_491, by reduce_mod_char; decide⟩

private theorem prime_1989019 : Nat.Prime 1989019 := by
  refine primeOfLucasCertificate 1989019 2 [(2, 1), (3, 2), (110501, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_110501, by reduce_mod_char; decide⟩

private theorem prime_1989479 : Nat.Prime 1989479 := by
  refine primeOfLucasCertificate 1989479 7 [(2, 1), (113, 1), (8803, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_113, by reduce_mod_char; decide⟩
  · exact ⟨prime_8803, by reduce_mod_char; decide⟩

private theorem prime_1989947 : Nat.Prime 1989947 := by
  refine primeOfLucasCertificate 1989947 2 [(2, 1), (7, 1), (19, 1), (7481, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_7481, by reduce_mod_char; decide⟩

private theorem prime_1990381 : Nat.Prime 1990381 := by
  refine primeOfLucasCertificate 1990381 2 [(2, 2), (3, 1), (5, 1), (7, 2), (677, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_677, by reduce_mod_char; decide⟩

private theorem prime_1990831 : Nat.Prime 1990831 := by
  refine primeOfLucasCertificate 1990831 12 [(2, 1), (3, 1), (5, 1), (66361, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_66361, by reduce_mod_char; decide⟩

private theorem prime_1991293 : Nat.Prime 1991293 := by
  refine primeOfLucasCertificate 1991293 2 [(2, 2), (3, 1), (165941, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_165941, by reduce_mod_char; decide⟩

private theorem prime_1991761 : Nat.Prime 1991761 := by
  refine primeOfLucasCertificate 1991761 11 [(2, 4), (3, 1), (5, 1), (43, 1), (193, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_193, by reduce_mod_char; decide⟩

private theorem prime_1992227 : Nat.Prime 1992227 := by
  refine primeOfLucasCertificate 1992227 2 [(2, 1), (19, 1), (103, 1), (509, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩
  · exact ⟨prime_509, by reduce_mod_char; decide⟩

private theorem prime_1992691 : Nat.Prime 1992691 := by
  refine primeOfLucasCertificate 1992691 2 [(2, 1), (3, 2), (5, 1), (7, 1), (3163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_3163, by reduce_mod_char; decide⟩

private theorem prime_1993151 : Nat.Prime 1993151 := by
  refine primeOfLucasCertificate 1993151 17 [(2, 1), (5, 2), (39863, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_39863, by reduce_mod_char; decide⟩

private theorem prime_1993603 : Nat.Prime 1993603 := by
  refine primeOfLucasCertificate 1993603 2 [(2, 1), (3, 1), (13, 1), (61, 1), (419, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_419, by reduce_mod_char; decide⟩

private theorem prime_1994059 : Nat.Prime 1994059 := by
  refine primeOfLucasCertificate 1994059 2 [(2, 1), (3, 5), (11, 1), (373, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_373, by reduce_mod_char; decide⟩

private theorem prime_1994521 : Nat.Prime 1994521 := by
  refine primeOfLucasCertificate 1994521 19 [(2, 3), (3, 1), (5, 1), (11, 1), (1511, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1511, by reduce_mod_char; decide⟩

private theorem prime_1994989 : Nat.Prime 1994989 := by
  refine primeOfLucasCertificate 1994989 2 [(2, 2), (3, 1), (83, 1), (2003, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_2003, by reduce_mod_char; decide⟩

private theorem prime_1995449 : Nat.Prime 1995449 := by
  refine primeOfLucasCertificate 1995449 3 [(2, 3), (7, 1), (13, 1), (2741, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_2741, by reduce_mod_char; decide⟩

private theorem prime_1995913 : Nat.Prime 1995913 := by
  refine primeOfLucasCertificate 1995913 5 [(2, 3), (3, 2), (19, 1), (1459, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_1459, by reduce_mod_char; decide⟩

private theorem prime_1996381 : Nat.Prime 1996381 := by
  refine primeOfLucasCertificate 1996381 6 [(2, 2), (3, 3), (5, 1), (3697, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_3697, by reduce_mod_char; decide⟩

private theorem prime_1996849 : Nat.Prime 1996849 := by
  refine primeOfLucasCertificate 1996849 22 [(2, 4), (3, 2), (7, 2), (283, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_283, by reduce_mod_char; decide⟩

private theorem prime_1997321 : Nat.Prime 1997321 := by
  refine primeOfLucasCertificate 1997321 3 [(2, 3), (5, 1), (13, 1), (23, 1), (167, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_167, by reduce_mod_char; decide⟩

private theorem prime_1997773 : Nat.Prime 1997773 := by
  refine primeOfLucasCertificate 1997773 2 [(2, 2), (3, 1), (7, 1), (17, 1), (1399, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_1399, by reduce_mod_char; decide⟩

private theorem prime_1998233 : Nat.Prime 1998233 := by
  refine primeOfLucasCertificate 1998233 3 [(2, 3), (249779, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_249779, by reduce_mod_char; decide⟩

private theorem prime_1998701 : Nat.Prime 1998701 := by
  refine primeOfLucasCertificate 1998701 7 [(2, 2), (5, 2), (11, 1), (23, 1), (79, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_23, by reduce_mod_char; decide⟩
  · exact ⟨prime_79, by reduce_mod_char; decide⟩

private theorem prime_1999163 : Nat.Prime 1999163 := by
  refine primeOfLucasCertificate 1999163 2 [(2, 1), (11, 3), (751, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_751, by reduce_mod_char; decide⟩

private theorem prime_1999633 : Nat.Prime 1999633 := by
  refine primeOfLucasCertificate 1999633 5 [(2, 4), (3, 1), (41659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_41659, by reduce_mod_char; decide⟩

private theorem prime_2000093 : Nat.Prime 2000093 := by
  refine primeOfLucasCertificate 2000093 2 [(2, 2), (19, 1), (26317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_26317, by reduce_mod_char; decide⟩

private theorem prime_2000539 : Nat.Prime 2000539 := by
  refine primeOfLucasCertificate 2000539 10 [(2, 1), (3, 4), (53, 1), (233, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_53, by reduce_mod_char; decide⟩
  · exact ⟨prime_233, by reduce_mod_char; decide⟩

private theorem prime_2000989 : Nat.Prime 2000989 := by
  refine primeOfLucasCertificate 2000989 6 [(2, 2), (3, 2), (11, 1), (31, 1), (163, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_163, by reduce_mod_char; decide⟩

private theorem prime_2001451 : Nat.Prime 2001451 := by
  refine primeOfLucasCertificate 2001451 2 [(2, 1), (3, 1), (5, 2), (11, 1), (1213, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_1213, by reduce_mod_char; decide⟩

private theorem prime_2001919 : Nat.Prime 2001919 := by
  refine primeOfLucasCertificate 2001919 3 [(2, 1), (3, 1), (31, 1), (47, 1), (229, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩
  · exact ⟨prime_229, by reduce_mod_char; decide⟩

private theorem prime_2002387 : Nat.Prime 2002387 := by
  refine primeOfLucasCertificate 2002387 3 [(2, 1), (3, 1), (61, 1), (5471, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_61, by reduce_mod_char; decide⟩
  · exact ⟨prime_5471, by reduce_mod_char; decide⟩

private theorem prime_2002853 : Nat.Prime 2002853 := by
  refine primeOfLucasCertificate 2002853 2 [(2, 2), (500713, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_500713, by reduce_mod_char; decide⟩

private theorem prime_2003321 : Nat.Prime 2003321 := by
  refine primeOfLucasCertificate 2003321 3 [(2, 3), (5, 1), (11, 1), (29, 1), (157, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_157, by reduce_mod_char; decide⟩

private theorem prime_2003767 : Nat.Prime 2003767 := by
  refine primeOfLucasCertificate 2003767 5 [(2, 1), (3, 1), (521, 1), (641, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_521, by reduce_mod_char; decide⟩
  · exact ⟨prime_641, by reduce_mod_char; decide⟩

private theorem prime_2004227 : Nat.Prime 2004227 := by
  refine primeOfLucasCertificate 2004227 2 [(2, 1), (7, 1), (143159, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_143159, by reduce_mod_char; decide⟩

private theorem prime_2004679 : Nat.Prime 2004679 := by
  refine primeOfLucasCertificate 2004679 6 [(2, 1), (3, 2), (13, 2), (659, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_659, by reduce_mod_char; decide⟩

private theorem prime_2005151 : Nat.Prime 2005151 := by
  refine primeOfLucasCertificate 2005151 7 [(2, 1), (5, 2), (7, 1), (17, 1), (337, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_337, by reduce_mod_char; decide⟩

private theorem prime_2005613 : Nat.Prime 2005613 := by
  refine primeOfLucasCertificate 2005613 2 [(2, 2), (7, 1), (83, 1), (863, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_83, by reduce_mod_char; decide⟩
  · exact ⟨prime_863, by reduce_mod_char; decide⟩

private theorem prime_2006071 : Nat.Prime 2006071 := by
  refine primeOfLucasCertificate 2006071 3 [(2, 1), (3, 1), (5, 1), (11, 1), (6079, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_11, by reduce_mod_char; decide⟩
  · exact ⟨prime_6079, by reduce_mod_char; decide⟩

private theorem prime_2006507 : Nat.Prime 2006507 := by
  refine primeOfLucasCertificate 2006507 2 [(2, 1), (31, 1), (32363, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_32363, by reduce_mod_char; decide⟩

private theorem prime_2006959 : Nat.Prime 2006959 := by
  refine primeOfLucasCertificate 2006959 3 [(2, 1), (3, 1), (334493, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_334493, by reduce_mod_char; decide⟩

private theorem prime_2007431 : Nat.Prime 2007431 := by
  refine primeOfLucasCertificate 2007431 17 [(2, 1), (5, 1), (197, 1), (1019, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_197, by reduce_mod_char; decide⟩
  · exact ⟨prime_1019, by reduce_mod_char; decide⟩

private theorem prime_2007899 : Nat.Prime 2007899 := by
  refine primeOfLucasCertificate 2007899 2 [(2, 1), (593, 1), (1693, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_593, by reduce_mod_char; decide⟩
  · exact ⟨prime_1693, by reduce_mod_char; decide⟩

private theorem prime_2008367 : Nat.Prime 2008367 := by
  refine primeOfLucasCertificate 2008367 5 [(2, 1), (29, 1), (31, 1), (1117, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_29, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_1117, by reduce_mod_char; decide⟩

private theorem prime_2008823 : Nat.Prime 2008823 := by
  refine primeOfLucasCertificate 2008823 5 [(2, 1), (17, 1), (59083, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_59083, by reduce_mod_char; decide⟩

private theorem prime_2009251 : Nat.Prime 2009251 := by
  refine primeOfLucasCertificate 2009251 2 [(2, 1), (3, 2), (5, 3), (19, 1), (47, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2009719 : Nat.Prime 2009719 := by
  refine primeOfLucasCertificate 2009719 3 [(2, 1), (3, 3), (37217, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37217, by reduce_mod_char; decide⟩

private theorem prime_2010191 : Nat.Prime 2010191 := by
  refine primeOfLucasCertificate 2010191 14 [(2, 1), (5, 1), (7, 1), (13, 1), (47, 2)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_13, by reduce_mod_char; decide⟩
  · exact ⟨prime_47, by reduce_mod_char; decide⟩

private theorem prime_2010653 : Nat.Prime 2010653 := by
  refine primeOfLucasCertificate 2010653 2 [(2, 2), (7, 1), (71809, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_71809, by reduce_mod_char; decide⟩

private theorem prime_2011123 : Nat.Prime 2011123 := by
  refine primeOfLucasCertificate 2011123 3 [(2, 1), (3, 3), (37243, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_37243, by reduce_mod_char; decide⟩

private theorem prime_2011591 : Nat.Prime 2011591 := by
  refine primeOfLucasCertificate 2011591 7 [(2, 1), (3, 2), (5, 1), (7, 1), (31, 1), (103, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_31, by reduce_mod_char; decide⟩
  · exact ⟨prime_103, by reduce_mod_char; decide⟩

private theorem prime_2012057 : Nat.Prime 2012057 := by
  refine primeOfLucasCertificate 2012057 3 [(2, 3), (43, 1), (5849, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_5849, by reduce_mod_char; decide⟩

private theorem prime_2012519 : Nat.Prime 2012519 := by
  refine primeOfLucasCertificate 2012519 11 [(2, 1), (19, 1), (211, 1), (251, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_19, by reduce_mod_char; decide⟩
  · exact ⟨prime_211, by reduce_mod_char; decide⟩
  · exact ⟨prime_251, by reduce_mod_char; decide⟩

private theorem prime_2012971 : Nat.Prime 2012971 := by
  refine primeOfLucasCertificate 2012971 2 [(2, 1), (3, 1), (5, 1), (17, 1), (3947, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_3947, by reduce_mod_char; decide⟩

private theorem prime_2013439 : Nat.Prime 2013439 := by
  refine primeOfLucasCertificate 2013439 15 [(2, 1), (3, 1), (7, 1), (47939, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_47939, by reduce_mod_char; decide⟩

private theorem prime_2013911 : Nat.Prime 2013911 := by
  refine primeOfLucasCertificate 2013911 7 [(2, 1), (5, 1), (37, 1), (5443, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_5, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_5443, by reduce_mod_char; decide⟩

private theorem prime_2014379 : Nat.Prime 2014379 := by
  refine primeOfLucasCertificate 2014379 2 [(2, 1), (43, 1), (59, 1), (397, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_43, by reduce_mod_char; decide⟩
  · exact ⟨prime_59, by reduce_mod_char; decide⟩
  · exact ⟨prime_397, by reduce_mod_char; decide⟩

private theorem prime_2014853 : Nat.Prime 2014853 := by
  refine primeOfLucasCertificate 2014853 2 [(2, 2), (7, 1), (227, 1), (317, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_7, by reduce_mod_char; decide⟩
  · exact ⟨prime_227, by reduce_mod_char; decide⟩
  · exact ⟨prime_317, by reduce_mod_char; decide⟩

private theorem prime_2015317 : Nat.Prime 2015317 := by
  refine primeOfLucasCertificate 2015317 5 [(2, 2), (3, 2), (17, 1), (37, 1), (89, 1)] (by decide) (by reduce_mod_char) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_2, by reduce_mod_char; decide⟩
  · exact ⟨prime_3, by reduce_mod_char; decide⟩
  · exact ⟨prime_17, by reduce_mod_char; decide⟩
  · exact ⟨prime_37, by reduce_mod_char; decide⟩
  · exact ⟨prime_89, by reduce_mod_char; decide⟩

theorem gapBatch048 : ∀ x : ℕ, 1885045 ≤ x → x ≤ 1906523 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1885045 1906523 [
    (⟨1885043, prime_1885043⟩, 1885500), (⟨1885501, prime_1885501⟩, 1885958), (⟨1885943, prime_1885943⟩, 1886400),
    (⟨1886389, prime_1886389⟩, 1886846), (⟨1886821, prime_1886821⟩, 1887278), (⟨1887253, prime_1887253⟩, 1887710),
    (⟨1887671, prime_1887671⟩, 1888128), (⟨1888129, prime_1888129⟩, 1888587), (⟨1888571, prime_1888571⟩, 1889029),
    (⟨1889029, prime_1889029⟩, 1889487), (⟨1889483, prime_1889483⟩, 1889941), (⟨1889831, prime_1889831⟩, 1890289),
    (⟨1890289, prime_1890289⟩, 1890747), (⟨1890743, prime_1890743⟩, 1891201), (⟨1891189, prime_1891189⟩, 1891647),
    (⟨1891639, prime_1891639⟩, 1892097), (⟨1892089, prime_1892089⟩, 1892547), (⟨1892537, prime_1892537⟩, 1892995),
    (⟨1892983, prime_1892983⟩, 1893441), (⟨1893431, prime_1893431⟩, 1893889), (⟨1893887, prime_1893887⟩, 1894345),
    (⟨1894339, prime_1894339⟩, 1894797), (⟨1894793, prime_1894793⟩, 1895251), (⟨1895249, prime_1895249⟩, 1895707),
    (⟨1895693, prime_1895693⟩, 1896151), (⟨1896151, prime_1896151⟩, 1896610), (⟨1896607, prime_1896607⟩, 1897066),
    (⟨1897057, prime_1897057⟩, 1897516), (⟨1897517, prime_1897517⟩, 1897976), (⟨1897969, prime_1897969⟩, 1898428),
    (⟨1898419, prime_1898419⟩, 1898878), (⟨1898873, prime_1898873⟩, 1899332), (⟨1899323, prime_1899323⟩, 1899782),
    (⟨1899769, prime_1899769⟩, 1900228), (⟨1900219, prime_1900219⟩, 1900678), (⟨1900673, prime_1900673⟩, 1901132),
    (⟨1901131, prime_1901131⟩, 1901590), (⟨1901567, prime_1901567⟩, 1902026), (⟨1902007, prime_1902007⟩, 1902466),
    (⟨1902463, prime_1902463⟩, 1902922), (⟨1902917, prime_1902917⟩, 1903376), (⟨1903373, prime_1903373⟩, 1903832),
    (⟨1903817, prime_1903817⟩, 1904276), (⟨1904267, prime_1904267⟩, 1904726), (⟨1904719, prime_1904719⟩, 1905179),
    (⟨1905179, prime_1905179⟩, 1905639), (⟨1905613, prime_1905613⟩, 1906073), (⟨1906063, prime_1906063⟩, 1906523)] (by decide +kernel)

theorem gapBatch049 : ∀ x : ℕ, 1906524 ≤ x → x ≤ 1928215 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1906524 1928215 [
    (⟨1906523, prime_1906523⟩, 1906983), (⟨1906969, prime_1906969⟩, 1907429), (⟨1907377, prime_1907377⟩, 1907837),
    (⟨1907837, prime_1907837⟩, 1908297), (⟨1908289, prime_1908289⟩, 1908749), (⟨1908749, prime_1908749⟩, 1909209),
    (⟨1909199, prime_1909199⟩, 1909659), (⟨1909651, prime_1909651⟩, 1910111), (⟨1910107, prime_1910107⟩, 1910567),
    (⟨1910567, prime_1910567⟩, 1911027), (⟨1911017, prime_1911017⟩, 1911477), (⟨1911467, prime_1911467⟩, 1911927),
    (⟨1911919, prime_1911919⟩, 1912379), (⟨1912373, prime_1912373⟩, 1912833), (⟨1912831, prime_1912831⟩, 1913292),
    (⟨1913293, prime_1913293⟩, 1913754), (⟨1913749, prime_1913749⟩, 1914210), (⟨1914197, prime_1914197⟩, 1914658),
    (⟨1914641, prime_1914641⟩, 1915102), (⟨1915103, prime_1915103⟩, 1915564), (⟨1915531, prime_1915531⟩, 1915992),
    (⟨1915993, prime_1915993⟩, 1916454), (⟨1916443, prime_1916443⟩, 1916904), (⟨1916881, prime_1916881⟩, 1917342),
    (⟨1917343, prime_1917343⟩, 1917804), (⟨1917793, prime_1917793⟩, 1918254), (⟨1918247, prime_1918247⟩, 1918708),
    (⟨1918687, prime_1918687⟩, 1919148), (⟨1919149, prime_1919149⟩, 1919610), (⟨1919591, prime_1919591⟩, 1920052),
    (⟨1920049, prime_1920049⟩, 1920510), (⟨1920497, prime_1920497⟩, 1920958), (⟨1920959, prime_1920959⟩, 1921420),
    (⟨1921417, prime_1921417⟩, 1921879), (⟨1921879, prime_1921879⟩, 1922341), (⟨1922339, prime_1922339⟩, 1922801),
    (⟨1922783, prime_1922783⟩, 1923245), (⟨1923221, prime_1923221⟩, 1923683), (⟨1923683, prime_1923683⟩, 1924145),
    (⟨1924141, prime_1924141⟩, 1924603), (⟨1924579, prime_1924579⟩, 1925041), (⟨1925041, prime_1925041⟩, 1925503),
    (⟨1925501, prime_1925501⟩, 1925963), (⟨1925933, prime_1925933⟩, 1926395), (⟨1926377, prime_1926377⟩, 1926839),
    (⟨1926839, prime_1926839⟩, 1927301), (⟨1927297, prime_1927297⟩, 1927759), (⟨1927753, prime_1927753⟩, 1928215)] (by decide +kernel)

theorem gapBatch050 : ∀ x : ℕ, 1928216 ≤ x → x ≤ 1950044 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1928216 1950044 [
    (⟨1928207, prime_1928207⟩, 1928669), (⟨1928659, prime_1928659⟩, 1929121), (⟨1929121, prime_1929121⟩, 1929583),
    (⟨1929581, prime_1929581⟩, 1930044), (⟨1930043, prime_1930043⟩, 1930506), (⟨1930493, prime_1930493⟩, 1930956),
    (⟨1930939, prime_1930939⟩, 1931402), (⟨1931399, prime_1931399⟩, 1931862), (⟨1931851, prime_1931851⟩, 1932314),
    (⟨1932283, prime_1932283⟩, 1932746), (⟨1932739, prime_1932739⟩, 1933202), (⟨1933199, prime_1933199⟩, 1933662),
    (⟨1933663, prime_1933663⟩, 1934126), (⟨1934117, prime_1934117⟩, 1934580), (⟨1934579, prime_1934579⟩, 1935042),
    (⟨1935007, prime_1935007⟩, 1935470), (⟨1935443, prime_1935443⟩, 1935906), (⟨1935907, prime_1935907⟩, 1936370),
    (⟨1936357, prime_1936357⟩, 1936820), (⟨1936819, prime_1936819⟩, 1937282), (⟨1937261, prime_1937261⟩, 1937724),
    (⟨1937723, prime_1937723⟩, 1938187), (⟨1938179, prime_1938179⟩, 1938643), (⟨1938637, prime_1938637⟩, 1939101),
    (⟨1939097, prime_1939097⟩, 1939561), (⟨1939559, prime_1939559⟩, 1940023), (⟨1939999, prime_1939999⟩, 1940463),
    (⟨1940459, prime_1940459⟩, 1940923), (⟨1940903, prime_1940903⟩, 1941367), (⟨1941367, prime_1941367⟩, 1941831),
    (⟨1941827, prime_1941827⟩, 1942291), (⟨1942273, prime_1942273⟩, 1942737), (⟨1942729, prime_1942729⟩, 1943193),
    (⟨1943171, prime_1943171⟩, 1943635), (⟨1943629, prime_1943629⟩, 1944093), (⟨1944079, prime_1944079⟩, 1944543),
    (⟨1944539, prime_1944539⟩, 1945003), (⟨1945003, prime_1945003⟩, 1945467), (⟨1945457, prime_1945457⟩, 1945921),
    (⟨1945919, prime_1945919⟩, 1946383), (⟨1946377, prime_1946377⟩, 1946842), (⟨1946839, prime_1946839⟩, 1947304),
    (⟨1947287, prime_1947287⟩, 1947752), (⟨1947733, prime_1947733⟩, 1948198), (⟨1948187, prime_1948187⟩, 1948652),
    (⟨1948649, prime_1948649⟩, 1949114), (⟨1949113, prime_1949113⟩, 1949578), (⟨1949579, prime_1949579⟩, 1950044)] (by decide +kernel)

theorem gapBatch051 : ∀ x : ℕ, 1950045 ≤ x → x ≤ 1971721 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1950045 1971721 [
    (⟨1950043, prime_1950043⟩, 1950508), (⟨1950463, prime_1950463⟩, 1950928), (⟨1950919, prime_1950919⟩, 1951384),
    (⟨1951321, prime_1951321⟩, 1951786), (⟨1951783, prime_1951783⟩, 1952248), (⟨1952227, prime_1952227⟩, 1952692),
    (⟨1952693, prime_1952693⟩, 1953158), (⟨1953157, prime_1953157⟩, 1953622), (⟨1953617, prime_1953617⟩, 1954082),
    (⟨1954033, prime_1954033⟩, 1954498), (⟨1954489, prime_1954489⟩, 1954955), (⟨1954951, prime_1954951⟩, 1955417),
    (⟨1955417, prime_1955417⟩, 1955883), (⟨1955873, prime_1955873⟩, 1956339), (⟨1956337, prime_1956337⟩, 1956803),
    (⟨1956793, prime_1956793⟩, 1957259), (⟨1957243, prime_1957243⟩, 1957709), (⟨1957693, prime_1957693⟩, 1958159),
    (⟨1958137, prime_1958137⟩, 1958603), (⟨1958603, prime_1958603⟩, 1959069), (⟨1959053, prime_1959053⟩, 1959519),
    (⟨1959487, prime_1959487⟩, 1959953), (⟨1959949, prime_1959949⟩, 1960415), (⟨1960397, prime_1960397⟩, 1960863),
    (⟨1960837, prime_1960837⟩, 1961303), (⟨1961257, prime_1961257⟩, 1961723), (⟨1961683, prime_1961683⟩, 1962149),
    (⟨1962139, prime_1962139⟩, 1962605), (⟨1962593, prime_1962593⟩, 1963059), (⟨1963057, prime_1963057⟩, 1963524),
    (⟨1963513, prime_1963513⟩, 1963980), (⟨1963981, prime_1963981⟩, 1964448), (⟨1964447, prime_1964447⟩, 1964914),
    (⟨1964899, prime_1964899⟩, 1965366), (⟨1965347, prime_1965347⟩, 1965814), (⟨1965781, prime_1965781⟩, 1966248),
    (⟨1966241, prime_1966241⟩, 1966708), (⟨1966697, prime_1966697⟩, 1967164), (⟨1967149, prime_1967149⟩, 1967616),
    (⟨1967599, prime_1967599⟩, 1968066), (⟨1968061, prime_1968061⟩, 1968528), (⟨1968521, prime_1968521⟩, 1968988),
    (⟨1968983, prime_1968983⟩, 1969450), (⟨1969447, prime_1969447⟩, 1969914), (⟨1969907, prime_1969907⟩, 1970374),
    (⟨1970369, prime_1970369⟩, 1970836), (⟨1970809, prime_1970809⟩, 1971276), (⟨1971253, prime_1971253⟩, 1971721)] (by decide +kernel)

theorem gapBatch052 : ∀ x : ℕ, 1971722 ≤ x → x ≤ 1993621 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1971722 1993621 [
    (⟨1971709, prime_1971709⟩, 1972177), (⟨1972177, prime_1972177⟩, 1972645), (⟨1972643, prime_1972643⟩, 1973111),
    (⟨1973087, prime_1973087⟩, 1973555), (⟨1973539, prime_1973539⟩, 1974007), (⟨1973999, prime_1973999⟩, 1974467),
    (⟨1974457, prime_1974457⟩, 1974925), (⟨1974923, prime_1974923⟩, 1975391), (⟨1975387, prime_1975387⟩, 1975855),
    (⟨1975823, prime_1975823⟩, 1976291), (⟨1976243, prime_1976243⟩, 1976711), (⟨1976707, prime_1976707⟩, 1977175),
    (⟨1977163, prime_1977163⟩, 1977631), (⟨1977631, prime_1977631⟩, 1978099), (⟨1978091, prime_1978091⟩, 1978559),
    (⟨1978541, prime_1978541⟩, 1979009), (⟨1978997, prime_1978997⟩, 1979465), (⟨1979441, prime_1979441⟩, 1979909),
    (⟨1979899, prime_1979899⟩, 1980368), (⟨1980367, prime_1980367⟩, 1980836), (⟨1980821, prime_1980821⟩, 1981290),
    (⟨1981277, prime_1981277⟩, 1981746), (⟨1981739, prime_1981739⟩, 1982208), (⟨1982207, prime_1982207⟩, 1982676),
    (⟨1982671, prime_1982671⟩, 1983140), (⟨1983109, prime_1983109⟩, 1983578), (⟨1983563, prime_1983563⟩, 1984032),
    (⟨1984013, prime_1984013⟩, 1984482), (⟨1984471, prime_1984471⟩, 1984940), (⟨1984921, prime_1984921⟩, 1985390),
    (⟨1985377, prime_1985377⟩, 1985846), (⟨1985803, prime_1985803⟩, 1986272), (⟨1986253, prime_1986253⟩, 1986722),
    (⟨1986713, prime_1986713⟩, 1987182), (⟨1987157, prime_1987157⟩, 1987626), (⟨1987621, prime_1987621⟩, 1988090),
    (⟨1988089, prime_1988089⟩, 1988558), (⟨1988551, prime_1988551⟩, 1989021), (⟨1989019, prime_1989019⟩, 1989489),
    (⟨1989479, prime_1989479⟩, 1989949), (⟨1989947, prime_1989947⟩, 1990417), (⟨1990381, prime_1990381⟩, 1990851),
    (⟨1990831, prime_1990831⟩, 1991301), (⟨1991293, prime_1991293⟩, 1991763), (⟨1991761, prime_1991761⟩, 1992231),
    (⟨1992227, prime_1992227⟩, 1992697), (⟨1992691, prime_1992691⟩, 1993161), (⟨1993151, prime_1993151⟩, 1993621)] (by decide +kernel)

theorem gapBatch053 : ∀ x : ℕ, 1993622 ≤ x → x ≤ 2015790 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x :=
  certifyGapIntervals 1993622 2015790 [
    (⟨1993603, prime_1993603⟩, 1994073), (⟨1994059, prime_1994059⟩, 1994529), (⟨1994521, prime_1994521⟩, 1994991),
    (⟨1994989, prime_1994989⟩, 1995459), (⟨1995449, prime_1995449⟩, 1995919), (⟨1995913, prime_1995913⟩, 1996383),
    (⟨1996381, prime_1996381⟩, 1996851), (⟨1996849, prime_1996849⟩, 1997320), (⟨1997321, prime_1997321⟩, 1997792),
    (⟨1997773, prime_1997773⟩, 1998244), (⟨1998233, prime_1998233⟩, 1998704), (⟨1998701, prime_1998701⟩, 1999172),
    (⟨1999163, prime_1999163⟩, 1999634), (⟨1999633, prime_1999633⟩, 2000104), (⟨2000093, prime_2000093⟩, 2000564),
    (⟨2000539, prime_2000539⟩, 2001010), (⟨2000989, prime_2000989⟩, 2001460), (⟨2001451, prime_2001451⟩, 2001922),
    (⟨2001919, prime_2001919⟩, 2002390), (⟨2002387, prime_2002387⟩, 2002858), (⟨2002853, prime_2002853⟩, 2003324),
    (⟨2003321, prime_2003321⟩, 2003792), (⟨2003767, prime_2003767⟩, 2004238), (⟨2004227, prime_2004227⟩, 2004698),
    (⟨2004679, prime_2004679⟩, 2005150), (⟨2005151, prime_2005151⟩, 2005623), (⟨2005613, prime_2005613⟩, 2006085),
    (⟨2006071, prime_2006071⟩, 2006543), (⟨2006507, prime_2006507⟩, 2006979), (⟨2006959, prime_2006959⟩, 2007431),
    (⟨2007431, prime_2007431⟩, 2007903), (⟨2007899, prime_2007899⟩, 2008371), (⟨2008367, prime_2008367⟩, 2008839),
    (⟨2008823, prime_2008823⟩, 2009295), (⟨2009251, prime_2009251⟩, 2009723), (⟨2009719, prime_2009719⟩, 2010191),
    (⟨2010191, prime_2010191⟩, 2010663), (⟨2010653, prime_2010653⟩, 2011125), (⟨2011123, prime_2011123⟩, 2011595),
    (⟨2011591, prime_2011591⟩, 2012063), (⟨2012057, prime_2012057⟩, 2012529), (⟨2012519, prime_2012519⟩, 2012991),
    (⟨2012971, prime_2012971⟩, 2013443), (⟨2013439, prime_2013439⟩, 2013911), (⟨2013911, prime_2013911⟩, 2014384),
    (⟨2014379, prime_2014379⟩, 2014852), (⟨2014853, prime_2014853⟩, 2015326), (⟨2015317, prime_2015317⟩, 2015790)] (by decide +kernel)

end GrahamPrimeGaps.Part08
