import OMAReductions.R_oeis_a284027_R2_H1_R1

open OMA.R_oeis_a284027_R2

/-- Read the initial light cone from the certified generation 22 grid,
then evaluate the three remaining neighborhood updates. -/
theorem OMA.solution : OMA.R_oeis_a284027_R2_H1_R1.H1 := by
  unfold OMA.R_oeis_a284027_R2_H1_R1.H1
  simp only [cell_succ 24, cell_succ 23, cell_succ 22, cell_eq_gridVal 22 (by decide)]
  decide +kernel
