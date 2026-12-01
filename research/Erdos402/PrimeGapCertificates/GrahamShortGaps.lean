import GrahamGapPart00
import GrahamGapPart01
import GrahamGapPart02
import GrahamGapPart03
import GrahamGapPart04
import GrahamGapPart05
import GrahamGapPart06
import GrahamGapPart07
import GrahamGapPart08
import GrahamGapPart09
import GrahamGapPart10
import GrahamGapPart11
import GrahamGapPart12
import GrahamGapPart13
import GrahamGapPart14
import GrahamGapPart15
import GrahamGapPart16
import GrahamGapPart17
import GrahamGapPart18
import GrahamGapPart19
import GrahamGapPart20
import GrahamGapPart21

/-! A certificate of the short prime-gap condition on the lower range. -/

namespace GrahamPrimeGaps

set_option maxHeartbeats 3000000 in
theorem shortGapsUpTo4000000 : ∀ x : ℕ, 1000000 ≤ x → x ≤ 4000000 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x := by
  intro x hLower hUpper
  by_cases h64 : x ≤ 2267032
  ·
    by_cases h32 : x ≤ 1577445
    ·
      by_cases h16 : x ≤ 1280850
      ·
        by_cases h8 : x ≤ 1144315
        ·
          by_cases h4 : x ≤ 1079103
          ·
            by_cases h2 : x ≤ 1047052
            ·
              by_cases h1 : x ≤ 1031211
              ·
                by_cases h0 : x ≤ 1015542
                ·
                  exact Part00.gapBatch000 x (by omega) (by omega)
                ·
                  exact Part00.gapBatch001 x (by omega) (by omega)
              ·
                exact Part00.gapBatch002 x (by omega) (by omega)
            ·
              by_cases h3 : x ≤ 1062986
              ·
                exact Part00.gapBatch003 x (by omega) (by omega)
              ·
                exact Part00.gapBatch004 x (by omega) (by omega)
          ·
            by_cases h6 : x ≤ 1111442
            ·
              by_cases h5 : x ≤ 1095269
              ·
                exact Part00.gapBatch005 x (by omega) (by omega)
              ·
                exact Part01.gapBatch006 x (by omega) (by omega)
            ·
              by_cases h7 : x ≤ 1127814
              ·
                exact Part01.gapBatch007 x (by omega) (by omega)
              ·
                exact Part01.gapBatch008 x (by omega) (by omega)
        ·
          by_cases h12 : x ≤ 1211453
          ·
            by_cases h10 : x ≤ 1177604
            ·
              by_cases h9 : x ≤ 1160878
              ·
                exact Part01.gapBatch009 x (by omega) (by omega)
              ·
                exact Part01.gapBatch010 x (by omega) (by omega)
            ·
              by_cases h11 : x ≤ 1194675
              ·
                exact Part01.gapBatch011 x (by omega) (by omega)
              ·
                exact Part02.gapBatch012 x (by omega) (by omega)
          ·
            by_cases h14 : x ≤ 1245929
            ·
              by_cases h13 : x ≤ 1228660
              ·
                exact Part02.gapBatch013 x (by omega) (by omega)
              ·
                exact Part02.gapBatch014 x (by omega) (by omega)
            ·
              by_cases h15 : x ≤ 1263381
              ·
                exact Part02.gapBatch015 x (by omega) (by omega)
              ·
                exact Part02.gapBatch016 x (by omega) (by omega)
      ·
        by_cases h24 : x ≤ 1425206
        ·
          by_cases h20 : x ≤ 1351934
          ·
            by_cases h18 : x ≤ 1316055
            ·
              by_cases h17 : x ≤ 1298436
              ·
                exact Part02.gapBatch017 x (by omega) (by omega)
              ·
                exact Part03.gapBatch018 x (by omega) (by omega)
            ·
              by_cases h19 : x ≤ 1333955
              ·
                exact Part03.gapBatch019 x (by omega) (by omega)
              ·
                exact Part03.gapBatch020 x (by omega) (by omega)
          ·
            by_cases h22 : x ≤ 1388313
            ·
              by_cases h21 : x ≤ 1370047
              ·
                exact Part03.gapBatch021 x (by omega) (by omega)
              ·
                exact Part03.gapBatch022 x (by omega) (by omega)
            ·
              by_cases h23 : x ≤ 1406706
              ·
                exact Part03.gapBatch023 x (by omega) (by omega)
              ·
                exact Part04.gapBatch024 x (by omega) (by omega)
        ·
          by_cases h28 : x ≤ 1500589
          ·
            by_cases h26 : x ≤ 1462806
            ·
              by_cases h25 : x ≤ 1443987
              ·
                exact Part04.gapBatch025 x (by omega) (by omega)
              ·
                exact Part04.gapBatch026 x (by omega) (by omega)
            ·
              by_cases h27 : x ≤ 1481686
              ·
                exact Part04.gapBatch027 x (by omega) (by omega)
              ·
                exact Part04.gapBatch028 x (by omega) (by omega)
          ·
            by_cases h30 : x ≤ 1538766
            ·
              by_cases h29 : x ≤ 1519701
              ·
                exact Part04.gapBatch029 x (by omega) (by omega)
              ·
                exact Part05.gapBatch030 x (by omega) (by omega)
            ·
              by_cases h31 : x ≤ 1558069
              ·
                exact Part05.gapBatch031 x (by omega) (by omega)
              ·
                exact Part05.gapBatch032 x (by omega) (by omega)
    ·
      by_cases h48 : x ≤ 1906523
      ·
        by_cases h40 : x ≤ 1738260
        ·
          by_cases h36 : x ≤ 1656856
          ·
            by_cases h34 : x ≤ 1616966
            ·
              by_cases h33 : x ≤ 1597160
              ·
                exact Part05.gapBatch033 x (by omega) (by omega)
              ·
                exact Part05.gapBatch034 x (by omega) (by omega)
            ·
              by_cases h35 : x ≤ 1636927
              ·
                exact Part05.gapBatch035 x (by omega) (by omega)
              ·
                exact Part06.gapBatch036 x (by omega) (by omega)
          ·
            by_cases h38 : x ≤ 1697377
            ·
              by_cases h37 : x ≤ 1677144
              ·
                exact Part06.gapBatch037 x (by omega) (by omega)
              ·
                exact Part06.gapBatch038 x (by omega) (by omega)
            ·
              by_cases h39 : x ≤ 1717773
              ·
                exact Part06.gapBatch039 x (by omega) (by omega)
              ·
                exact Part06.gapBatch040 x (by omega) (by omega)
        ·
          by_cases h44 : x ≤ 1821448
          ·
            by_cases h42 : x ≤ 1779553
            ·
              by_cases h41 : x ≤ 1758801
              ·
                exact Part06.gapBatch041 x (by omega) (by omega)
              ·
                exact Part07.gapBatch042 x (by omega) (by omega)
            ·
              by_cases h43 : x ≤ 1800416
              ·
                exact Part07.gapBatch043 x (by omega) (by omega)
              ·
                exact Part07.gapBatch044 x (by omega) (by omega)
          ·
            by_cases h46 : x ≤ 1863702
            ·
              by_cases h45 : x ≤ 1842525
              ·
                exact Part07.gapBatch045 x (by omega) (by omega)
              ·
                exact Part07.gapBatch046 x (by omega) (by omega)
            ·
              by_cases h47 : x ≤ 1885044
              ·
                exact Part07.gapBatch047 x (by omega) (by omega)
              ·
                exact Part08.gapBatch048 x (by omega) (by omega)
      ·
        by_cases h56 : x ≤ 2082607
        ·
          by_cases h52 : x ≤ 1993621
          ·
            by_cases h50 : x ≤ 1950044
            ·
              by_cases h49 : x ≤ 1928215
              ·
                exact Part08.gapBatch049 x (by omega) (by omega)
              ·
                exact Part08.gapBatch050 x (by omega) (by omega)
            ·
              by_cases h51 : x ≤ 1971721
              ·
                exact Part08.gapBatch051 x (by omega) (by omega)
              ·
                exact Part08.gapBatch052 x (by omega) (by omega)
          ·
            by_cases h54 : x ≤ 2037854
            ·
              by_cases h53 : x ≤ 2015790
              ·
                exact Part08.gapBatch053 x (by omega) (by omega)
              ·
                exact Part09.gapBatch054 x (by omega) (by omega)
            ·
              by_cases h55 : x ≤ 2060127
              ·
                exact Part09.gapBatch055 x (by omega) (by omega)
              ·
                exact Part09.gapBatch056 x (by omega) (by omega)
        ·
          by_cases h60 : x ≤ 2173710
          ·
            by_cases h58 : x ≤ 2127865
            ·
              by_cases h57 : x ≤ 2105140
              ·
                exact Part09.gapBatch057 x (by omega) (by omega)
              ·
                exact Part09.gapBatch058 x (by omega) (by omega)
            ·
              by_cases h59 : x ≤ 2150697
              ·
                exact Part09.gapBatch059 x (by omega) (by omega)
              ·
                exact Part10.gapBatch060 x (by omega) (by omega)
          ·
            by_cases h62 : x ≤ 2220167
            ·
              by_cases h61 : x ≤ 2196993
              ·
                exact Part10.gapBatch061 x (by omega) (by omega)
              ·
                exact Part10.gapBatch062 x (by omega) (by omega)
            ·
              by_cases h63 : x ≤ 2243526
              ·
                exact Part10.gapBatch063 x (by omega) (by omega)
              ·
                exact Part10.gapBatch064 x (by omega) (by omega)
  ·
    by_cases h96 : x ≤ 3085334
    ·
      by_cases h80 : x ≤ 2660062
      ·
        by_cases h72 : x ≤ 2459621
        ·
          by_cases h68 : x ≤ 2362411
          ·
            by_cases h66 : x ≤ 2314484
            ·
              by_cases h65 : x ≤ 2290843
              ·
                exact Part10.gapBatch065 x (by omega) (by omega)
              ·
                exact Part11.gapBatch066 x (by omega) (by omega)
            ·
              by_cases h67 : x ≤ 2338410
              ·
                exact Part11.gapBatch067 x (by omega) (by omega)
              ·
                exact Part11.gapBatch068 x (by omega) (by omega)
          ·
            by_cases h70 : x ≤ 2410790
            ·
              by_cases h69 : x ≤ 2386581
              ·
                exact Part11.gapBatch069 x (by omega) (by omega)
              ·
                exact Part11.gapBatch070 x (by omega) (by omega)
            ·
              by_cases h71 : x ≤ 2435219
              ·
                exact Part11.gapBatch071 x (by omega) (by omega)
              ·
                exact Part12.gapBatch072 x (by omega) (by omega)
        ·
          by_cases h76 : x ≤ 2558784
          ·
            by_cases h74 : x ≤ 2508960
            ·
              by_cases h73 : x ≤ 2484128
              ·
                exact Part12.gapBatch073 x (by omega) (by omega)
              ·
                exact Part12.gapBatch074 x (by omega) (by omega)
            ·
              by_cases h75 : x ≤ 2533821
              ·
                exact Part12.gapBatch075 x (by omega) (by omega)
              ·
                exact Part12.gapBatch076 x (by omega) (by omega)
          ·
            by_cases h78 : x ≤ 2609279
            ·
              by_cases h77 : x ≤ 2584034
              ·
                exact Part12.gapBatch077 x (by omega) (by omega)
              ·
                exact Part13.gapBatch078 x (by omega) (by omega)
            ·
              by_cases h79 : x ≤ 2634553
              ·
                exact Part13.gapBatch079 x (by omega) (by omega)
              ·
                exact Part13.gapBatch080 x (by omega) (by omega)
      ·
        by_cases h88 : x ≤ 2868907
        ·
          by_cases h84 : x ≤ 2763511
          ·
            by_cases h82 : x ≤ 2711545
            ·
              by_cases h81 : x ≤ 2685667
              ·
                exact Part13.gapBatch081 x (by omega) (by omega)
              ·
                exact Part13.gapBatch082 x (by omega) (by omega)
            ·
              by_cases h83 : x ≤ 2737462
              ·
                exact Part13.gapBatch083 x (by omega) (by omega)
              ·
                exact Part14.gapBatch084 x (by omega) (by omega)
          ·
            by_cases h86 : x ≤ 2815928
            ·
              by_cases h85 : x ≤ 2789733
              ·
                exact Part14.gapBatch085 x (by omega) (by omega)
              ·
                exact Part14.gapBatch086 x (by omega) (by omega)
            ·
              by_cases h87 : x ≤ 2842384
              ·
                exact Part14.gapBatch087 x (by omega) (by omega)
              ·
                exact Part14.gapBatch088 x (by omega) (by omega)
        ·
          by_cases h92 : x ≤ 2975937
          ·
            by_cases h90 : x ≤ 2921940
            ·
              by_cases h89 : x ≤ 2895314
              ·
                exact Part14.gapBatch089 x (by omega) (by omega)
              ·
                exact Part15.gapBatch090 x (by omega) (by omega)
            ·
              by_cases h91 : x ≤ 2948925
              ·
                exact Part15.gapBatch091 x (by omega) (by omega)
              ·
                exact Part15.gapBatch092 x (by omega) (by omega)
          ·
            by_cases h94 : x ≤ 3030333
            ·
              by_cases h93 : x ≤ 3003036
              ·
                exact Part15.gapBatch093 x (by omega) (by omega)
              ·
                exact Part15.gapBatch094 x (by omega) (by omega)
            ·
              by_cases h95 : x ≤ 3057809
              ·
                exact Part15.gapBatch095 x (by omega) (by omega)
              ·
                exact Part16.gapBatch096 x (by omega) (by omega)
    ·
      by_cases h112 : x ≤ 3541148
      ·
        by_cases h104 : x ≤ 3309173
        ·
          by_cases h100 : x ≤ 3196028
          ·
            by_cases h98 : x ≤ 3140317
            ·
              by_cases h97 : x ≤ 3112855
              ·
                exact Part16.gapBatch097 x (by omega) (by omega)
              ·
                exact Part16.gapBatch098 x (by omega) (by omega)
            ·
              by_cases h99 : x ≤ 3168006
              ·
                exact Part16.gapBatch099 x (by omega) (by omega)
              ·
                exact Part16.gapBatch100 x (by omega) (by omega)
          ·
            by_cases h102 : x ≤ 3252474
            ·
              by_cases h101 : x ≤ 3224201
              ·
                exact Part16.gapBatch101 x (by omega) (by omega)
              ·
                exact Part17.gapBatch102 x (by omega) (by omega)
            ·
              by_cases h103 : x ≤ 3280834
              ·
                exact Part17.gapBatch103 x (by omega) (by omega)
              ·
                exact Part17.gapBatch104 x (by omega) (by omega)
        ·
          by_cases h108 : x ≤ 3424145
          ·
            by_cases h106 : x ≤ 3366318
            ·
              by_cases h105 : x ≤ 3337719
              ·
                exact Part17.gapBatch105 x (by omega) (by omega)
              ·
                exact Part17.gapBatch106 x (by omega) (by omega)
            ·
              by_cases h107 : x ≤ 3395193
              ·
                exact Part17.gapBatch107 x (by omega) (by omega)
              ·
                exact Part18.gapBatch108 x (by omega) (by omega)
          ·
            by_cases h110 : x ≤ 3482558
            ·
              by_cases h109 : x ≤ 3453342
              ·
                exact Part18.gapBatch109 x (by omega) (by omega)
              ·
                exact Part18.gapBatch110 x (by omega) (by omega)
            ·
              by_cases h111 : x ≤ 3511871
              ·
                exact Part18.gapBatch111 x (by omega) (by omega)
              ·
                exact Part18.gapBatch112 x (by omega) (by omega)
      ·
        by_cases h120 : x ≤ 3781655
        ·
          by_cases h116 : x ≤ 3660498
          ·
            by_cases h114 : x ≤ 3600483
            ·
              by_cases h113 : x ≤ 3570768
              ·
                exact Part18.gapBatch113 x (by omega) (by omega)
              ·
                exact Part19.gapBatch114 x (by omega) (by omega)
            ·
              by_cases h115 : x ≤ 3630466
              ·
                exact Part19.gapBatch115 x (by omega) (by omega)
              ·
                exact Part19.gapBatch116 x (by omega) (by omega)
          ·
            by_cases h118 : x ≤ 3720851
            ·
              by_cases h117 : x ≤ 3690603
              ·
                exact Part19.gapBatch117 x (by omega) (by omega)
              ·
                exact Part19.gapBatch118 x (by omega) (by omega)
            ·
              by_cases h119 : x ≤ 3751222
              ·
                exact Part19.gapBatch119 x (by omega) (by omega)
              ·
                exact Part20.gapBatch120 x (by omega) (by omega)
        ·
          by_cases h124 : x ≤ 3904847
          ·
            by_cases h122 : x ≤ 3843084
            ·
              by_cases h121 : x ≤ 3812307
              ·
                exact Part20.gapBatch121 x (by omega) (by omega)
              ·
                exact Part20.gapBatch122 x (by omega) (by omega)
            ·
              by_cases h123 : x ≤ 3873865
              ·
                exact Part20.gapBatch123 x (by omega) (by omega)
              ·
                exact Part20.gapBatch124 x (by omega) (by omega)
          ·
            by_cases h126 : x ≤ 3967204
            ·
              by_cases h125 : x ≤ 3935958
              ·
                exact Part20.gapBatch125 x (by omega) (by omega)
              ·
                exact Part21.gapBatch126 x (by omega) (by omega)
            ·
              by_cases h127 : x ≤ 3998645
              ·
                exact Part21.gapBatch127 x (by omega) (by omega)
              ·
                exact Part21.gapBatch128 x (by omega) (by omega)

end GrahamPrimeGaps

#print axioms GrahamPrimeGaps.shortGapsUpTo4000000
