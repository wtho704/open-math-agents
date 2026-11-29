import PairGreedy

namespace BarkerPairs
set_option maxHeartbeats 1700000 in
theorem series_of_law (f : ℕ → ℤ)
    (small : ∀ n ≤ 11, f n=([0,1,2,4,9,17,25,59,67,176,226,536] : List ℤ).getD n 0)
    (rec : ∀ n : ℕ, 11<n → f n=2*f (n-2)+4*f (n-4)-2*f (n-6)) :
    let X : PowerSeries ℤ := PowerSeries.X
    (1-2*X^2-4*X^4+2*X^6)*PowerSeries.mk f = X*(1-X)*(1+3*X+5*X^2+10*X^3+15*X^4+14*X^5+25*X^6+10*X^7+8*X^8+18*X^9) := by
  let X : PowerSeries ℤ := PowerSeries.X
  let G := PowerSeries.mk f
  change (1-2*X^2-4*X^4+2*X^6)*G=_
  calc
    _ = G-PowerSeries.C (2:ℤ)*(G*X^2)-PowerSeries.C (4:ℤ)*(G*X^4)+PowerSeries.C (2:ℤ)*(G*X^6) := by
      simp only [map_ofNat]; ring
    _ = PowerSeries.C (1:ℤ)*X^1+PowerSeries.C (2:ℤ)*X^2+PowerSeries.C (2:ℤ)*X^3+PowerSeries.C (5:ℤ)*X^4+PowerSeries.C (5:ℤ)*X^5-PowerSeries.C (1:ℤ)*X^6+PowerSeries.C (11:ℤ)*X^7-PowerSeries.C (15:ℤ)*X^8-PowerSeries.C (2:ℤ)*X^9+PowerSeries.C (10:ℤ)*X^10-PowerSeries.C (18:ℤ)*X^11 := by
      ext n
      simp only [X,G,map_sub,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_X_pow,PowerSeries.coeff_C,PowerSeries.coeff_mk]
      by_cases hn : n ≤ 11
      · interval_cases n <;> norm_num [small, List.getD]
      · have big : 11<n := by omega
        have d2 : 2 ≤ n := by omega
        have d4 : 4 ≤ n := by omega
        have d6 : 6 ≤ n := by omega
        simp only [d2,d4,d6,if_true]
        have hLe1 : 1 ≤ n := by omega
        have hNe1 : ¬n-1=0 := by omega
        have hLe2 : 2 ≤ n := by omega
        have hNe2 : ¬n-2=0 := by omega
        have hLe3 : 3 ≤ n := by omega
        have hNe3 : ¬n-3=0 := by omega
        have hLe4 : 4 ≤ n := by omega
        have hNe4 : ¬n-4=0 := by omega
        have hLe5 : 5 ≤ n := by omega
        have hNe5 : ¬n-5=0 := by omega
        have hLe6 : 6 ≤ n := by omega
        have hNe6 : ¬n-6=0 := by omega
        have hLe7 : 7 ≤ n := by omega
        have hNe7 : ¬n-7=0 := by omega
        have hLe8 : 8 ≤ n := by omega
        have hNe8 : ¬n-8=0 := by omega
        have hLe9 : 9 ≤ n := by omega
        have hNe9 : ¬n-9=0 := by omega
        have hLe10 : 10 ≤ n := by omega
        have hNe10 : ¬n-10=0 := by omega
        have hLe11 : 11 ≤ n := by omega
        have hNe11 : ¬n-11=0 := by omega
        simp only [hLe1,hNe1,hLe2,hNe2,hLe3,hNe3,hLe4,hNe4,hLe5,hNe5,hLe6,hNe6,hLe7,hNe7,hLe8,hNe8,hLe9,hNe9,hLe10,hNe10,hLe11,hNe11,if_true,if_false]
        rw [rec n big]; ring
    _ = _ := by simp only [map_ofNat,map_one]; ring

theorem predicted_gf :
    let X : PowerSeries ℤ := PowerSeries.X
    (1-2*X^2-4*X^4+2*X^6)*PowerSeries.mk (fun n => (b n:ℤ)) = X*(1-X)*(1+3*X+5*X^2+10*X^3+15*X^4+14*X^5+25*X^6+10*X^7+8*X^8+18*X^9) := by
  apply series_of_law _ _ predicted_recurrence
  intro n hn; interval_cases n <;> decide

end BarkerPairs
