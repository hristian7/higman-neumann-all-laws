import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

set_option maxHeartbeats 1500000 in
theorem Equation125133544_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation125133544 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X1) ◇ X2)) ◇ (X1 ◇ X3)) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ X4) = ((((X1 ◇ X1) ◇ X0) ◇ ((X5 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X2) ◇ X3)))) ◇ (X1 ◇ X5)) := superpose eq6 eq6 -- superposition 6,6
    have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X4)) ◇ (X0 ◇ X3)) ◇ ((X1 ◇ X2) ◇ (((X1 ◇ X1) ◇ (X5 ◇ X0)) ◇ ((X2 ◇ X1) ◇ X5)))) = X4 := superpose eq6 eq6 -- superposition 6,6
    have eq10 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X2) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3)) ◇ ((X2 ◇ X1) ◇ X4)) ◇ X0) ◇ (((X1 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0)))) = X4 := superpose eq6 eq6 -- superposition 6,6
    have eq11 (X0 X1 X2 X3 X4 X5 : G) : (((((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X1) ◇ X2))) ◇ (X4 ◇ X5)) ◇ (((X1 ◇ X3) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X1) ◇ X2))) ◇ X4)) ◇ X0) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq16 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X2) ◇ (((X1 ◇ X1) ◇ (X3 ◇ X0)) ◇ ((X2 ◇ X1) ◇ X3))) = ((((X4 ◇ X4) ◇ X5) ◇ ((X6 ◇ X4) ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X7 ◇ X5)) ◇ (X0 ◇ X7)))) ◇ (X4 ◇ X6)) := superpose eq6 eq8 -- superposition 8,6
    have eq63 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X0 ◇ X1) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X1) ◇ ((X0 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X2 ◇ (X1 ◇ X0))) ◇ ((X1 ◇ X0) ◇ X2))))))) := superpose eq9 eq10 -- superposition 10,9
    have eq724 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ X3) = ((X0 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X2 ◇ (X3 ◇ (X0 ◇ X1)))) ◇ ((X1 ◇ X0) ◇ X2))) := superpose eq16 eq8 -- superposition 8,16
    have eq1117 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X0 ◇ X0) ◇ (X7 ◇ (X2 ◇ (X0 ◇ X1)))) ◇ ((X1 ◇ X0) ◇ X7)) = (((((((X3 ◇ X3) ◇ (X4 ◇ X5)) ◇ ((X6 ◇ X3) ◇ X4)) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X5)) ◇ ((X6 ◇ X3) ◇ X4))) ◇ ((X0 ◇ X1) ◇ X2)) ◇ (((X3 ◇ X6) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X5)) ◇ ((X6 ◇ X3) ◇ X4))) ◇ (X0 ◇ X1))) ◇ X5) := superpose eq724 eq11 -- superposition 11,724
    have eq1165 (X0 X1 X2 X7 : G) : (((X0 ◇ X0) ◇ (X7 ◇ (X2 ◇ (X0 ◇ X1)))) ◇ ((X1 ◇ X0) ◇ X7)) = X2 := superpose eq11 eq1117 -- forward demodulation 1117,11
    have eq1444 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X3 ◇ (X4 ◇ ((X0 ◇ X1) ◇ X2)))) ◇ (((((X0 ◇ X0) ◇ (X5 ◇ (X2 ◇ (X0 ◇ X1)))) ◇ ((X1 ◇ X0) ◇ X5)) ◇ (X0 ◇ X1)) ◇ X3)) = X4 := superpose eq724 eq1165 -- superposition 1165,724
    have eq1455 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (X4 ◇ (X0 ◇ (X2 ◇ X1)))) = ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ (X1 ◇ X2)) ◇ X3)) := superpose eq1165 eq1165 -- superposition 1165,1165
    have eq1469 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X2) = (((X1 ◇ X1) ◇ X0) ◇ ((X3 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X3) ◇ (X0 ◇ (X2 ◇ X4)))))) := superpose eq1165 eq1165 -- superposition 1165,1165
    have eq1555 (X0 X1 X2 X4 X5 : G) : ((X1 ◇ X1) ◇ ((((X0 ◇ X0) ◇ (X5 ◇ (X2 ◇ (X0 ◇ X1)))) ◇ ((X1 ◇ X0) ◇ X5)) ◇ ((X4 ◇ ((X0 ◇ X1) ◇ X2)) ◇ (X1 ◇ X0)))) = X4 := superpose eq1455 eq1444 -- forward demodulation 1444,1455
    have eq1560 (X0 X1 X2 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X4 ◇ ((X0 ◇ X1) ◇ X2)) ◇ (X1 ◇ X0)))) = X4 := superpose eq1165 eq1555 -- forward demodulation 1555,1165
    have eq2123 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ (X1 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ X0)) := superpose eq63 eq1469 -- superposition 1469,63
    have eq2126 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X0 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) := superpose eq1469 eq1165 -- superposition 1165,1469
    have eq2140 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq6 eq2123 -- forward demodulation 2123,6
    have eq2247 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) := superpose eq2140 eq2126 -- superposition 2126,2140
    have eq2250 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq2140 eq2126 -- superposition 2126,2140
    have eq2276 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) := superpose eq2250 eq2247 -- forward demodulation 2247,2250
    have eq2277 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq2126 eq2276 -- forward demodulation 2276,2126
    have eq2278 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ X0)) ◇ (X0 ◇ X1)) = X0 := superpose eq2277 eq6 -- superposition 6,2277
    have eq2294 (X0 X1 : G) : ((((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X1 := superpose eq2277 eq6 -- superposition 6,2277
    have eq2446 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq2278 eq2126 -- superposition 2126,2278
    have eq2469 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq2277 eq2446 -- forward demodulation 2446,2277
    have eq2512 (X0 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq2469 eq1165 -- superposition 1165,2469
    have eq2525 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq2277 eq2512 -- forward demodulation 2512,2277
    have eq2538 (X0 : G) : (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq2525 eq1165 -- superposition 1165,2525
    have eq2581 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq2277 eq2538 -- forward demodulation 2538,2277
    have eq2820 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X0 ◇ (X1 ◇ X1)) ◇ X0) := superpose eq2294 eq2126 -- superposition 2126,2294
    have eq2823 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ (X1 ◇ X1)) ◇ X0) := superpose eq2277 eq2820 -- forward demodulation 2820,2277
    have eq2843 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq2823 eq2823 -- superposition 2823,2823
    have eq2860 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X1) ◇ ((X0 ◇ X1) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) := superpose eq2823 eq1560 -- superposition 1560,2823
    have eq2862 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq2823 eq2126 -- superposition 2126,2823
    have eq2877 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq2581 eq2860 -- forward demodulation 2860,2581
    have eq2886 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ (X0 ◇ X0))) := superpose eq2877 eq2877 -- superposition 2877,2877
    have eq3033 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X0))) ◇ (X1 ◇ X2)) := superpose eq2843 eq6 -- superposition 6,2843
    have eq3042 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (X2 ◇ X1)) ◇ (X1 ◇ X2)) := superpose eq2886 eq3033 -- forward demodulation 3033,2886
    have eq3063 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq2862 eq2294 -- superposition 2294,2862
    have eq3075 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq3042 eq3063 -- forward demodulation 3063,3042
    have eq3153 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq3075 eq7 -- superposition 7,3075
    subsumption eq3153 eq3075
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X1) ◇ X2)) ◇ (X1 ◇ X3)) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq21 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X1) ◇ X2)) ◇ (X1 ◇ X3)) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq22 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ X4) = ((((X1 ◇ X1) ◇ X0) ◇ ((X5 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X2) ◇ X3)))) ◇ (X1 ◇ X5)) := superpose eq7 eq7 -- superposition 7,7
  have eq24 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X2 ◇ X1) ◇ X1)) ◇ (X1 ◇ X2)) = X1 := superpose eq8 eq7 -- superposition 7,8
  have eq27 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X4)) ◇ (X0 ◇ X3)) ◇ ((X1 ◇ X2) ◇ (((X1 ◇ X1) ◇ (X5 ◇ X0)) ◇ ((X2 ◇ X1) ◇ X5)))) = X4 := superpose eq7 eq7 -- superposition 7,7
  have eq30 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ X3)) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X2)) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq41 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X0 ◇ X0)) = X2 := superpose eq8 eq24 -- superposition 24,8
  have eq85 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq8 eq41 -- superposition 41,8
  have eq126 (X0 X1 X2 X3 : G) : (X3 ◇ X1) = ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X3)) := superpose eq8 eq21 -- superposition 21,8
  have eq129 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq8 eq21 -- superposition 21,8
  have eq167 (X0 X1 X2 X3 : G) : (X3 ◇ X1) = (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X3)) := superpose eq85 eq126 -- forward demodulation 126,85
  have eq181 (X0 X1 X3 : G) : (X3 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X3)) := superpose eq85 eq167 -- forward demodulation 167,85
  have eq356 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq41 eq30 -- superposition 30,41
  have eq665 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X2) ◇ X0))) = ((((X4 ◇ X4) ◇ X5) ◇ ((X6 ◇ X4) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X3) ◇ X5)) ◇ X0))) ◇ (X4 ◇ X6)) := superpose eq30 eq22 -- superposition 22,30
  have eq764 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X2) ◇ X0))) = ((((X4 ◇ X4) ◇ X5) ◇ ((X6 ◇ X4) ◇ ((X5 ◇ (X2 ◇ X3)) ◇ X0))) ◇ (X4 ◇ X6)) := superpose eq181 eq665 -- forward demodulation 665,181
  have eq850 (X0 X2 X3 X4 X5 X6 : G) : (((X3 ◇ X2) ◇ X0) ◇ (X2 ◇ X2)) = ((((X4 ◇ X4) ◇ X5) ◇ ((X6 ◇ X4) ◇ ((X5 ◇ (X2 ◇ X3)) ◇ X0))) ◇ (X4 ◇ X6)) := superpose eq181 eq764 -- forward demodulation 764,181
  have eq904 (X0 X2 X3 X4 X5 X6 : G) : ((X3 ◇ X2) ◇ X0) = ((((X4 ◇ X4) ◇ X5) ◇ ((X6 ◇ X4) ◇ ((X5 ◇ (X2 ◇ X3)) ◇ X0))) ◇ (X4 ◇ X6)) := superpose eq356 eq850 -- forward demodulation 850,356
  have eq1182 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X1 ◇ X2) ◇ (((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ (X2 ◇ X0))) = ((((X5 ◇ X5) ◇ X6) ◇ ((X7 ◇ X5) ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (((X3 ◇ X4) ◇ (((X3 ◇ X3) ◇ (X8 ◇ X1)) ◇ ((X4 ◇ X3) ◇ X8))) ◇ X6)) ◇ X0))) ◇ (X5 ◇ X7)) := superpose eq27 eq22 -- superposition 22,27
  have eq1227 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X1 ◇ X2) ◇ (((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ (X2 ◇ X0))) = ((((X5 ◇ X5) ◇ X6) ◇ ((X7 ◇ X5) ◇ ((X6 ◇ ((X3 ◇ X4) ◇ (((X3 ◇ X3) ◇ (X8 ◇ X1)) ◇ ((X4 ◇ X3) ◇ X8)))) ◇ X0))) ◇ (X5 ◇ X7)) := superpose eq181 eq1182 -- forward demodulation 1182,181
  have eq1340 (X0 X1 X2 X3 X4 X8 : G) : ((X1 ◇ X2) ◇ (((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ (X2 ◇ X0))) = (((((X3 ◇ X3) ◇ (X8 ◇ X1)) ◇ ((X4 ◇ X3) ◇ X8)) ◇ (X3 ◇ X4)) ◇ X0) := superpose eq904 eq1227 -- forward demodulation 1227,904
  have eq1434 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X0) = ((X1 ◇ X2) ◇ (((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ (X2 ◇ X0))) := superpose eq7 eq1340 -- forward demodulation 1340,7
  have eq1501 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq181 eq1434 -- forward demodulation 1434,181
  have eq1569 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)) ◇ X5) = (X0 ◇ (X5 ◇ ((X1 ◇ X2) ◇ (((X1 ◇ X1) ◇ (X6 ◇ X4)) ◇ ((X2 ◇ X1) ◇ X6))))) := superpose eq27 eq1501 -- superposition 1501,27
  have eq1572 (X0 X1 X2 X3 : G) : ((X0 ◇ X2) ◇ X3) = ((X0 ◇ X1) ◇ (X3 ◇ (X1 ◇ X2))) := superpose eq1501 eq1501 -- superposition 1501,1501
  have eq1583 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X2) ◇ X0)) ◇ (X4 ◇ X4))) = ((X1 ◇ (X2 ◇ X3)) ◇ X0) := superpose eq30 eq1501 -- superposition 1501,30
  have eq1587 (X0 X1 X2 X3 : G) : (X2 ◇ (X0 ◇ X3)) = ((X2 ◇ (X1 ◇ X3)) ◇ (X0 ◇ X1)) := superpose eq1501 eq1501 -- superposition 1501,1501
  have eq1597 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq1501 eq15 -- superposition 15,1501
  have eq1700 (X0 X1 X2 X3 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ X0) = (X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X2) ◇ X0))) := superpose eq356 eq1583 -- forward demodulation 1583,356
  have eq1709 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)) ◇ X5) = (X0 ◇ (X5 ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ X4))))) := superpose eq1587 eq1569 -- forward demodulation 1569,1587
  have eq1737 (X0 X1 X2 X3 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ X0) = (X1 ◇ (X0 ◇ (X3 ◇ X2))) := superpose eq181 eq1700 -- forward demodulation 1700,181
  have eq1743 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)) ◇ X5) = (X0 ◇ (X5 ◇ ((X1 ◇ X2) ◇ (X4 ◇ (X2 ◇ X1))))) := superpose eq181 eq1709 -- forward demodulation 1709,181
  have eq1760 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)) ◇ X5) = (X0 ◇ (X5 ◇ ((X1 ◇ X1) ◇ X4))) := superpose eq1572 eq1743 -- forward demodulation 1743,1572
  have eq1772 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (X5 ◇ ((X1 ◇ X1) ◇ X4))) = ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X0)) ◇ (X5 ◇ (X3 ◇ X4))) := superpose eq1737 eq1760 -- forward demodulation 1760,1737
  have eq1783 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (X5 ◇ ((X1 ◇ X1) ◇ X4))) = (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ ((X5 ◇ (X3 ◇ X4)) ◇ (X0 ◇ X3))) := superpose eq1737 eq1772 -- forward demodulation 1772,1737
  have eq1792 (X0 X1 X3 X4 X5 : G) : (X0 ◇ (X5 ◇ ((X1 ◇ X1) ◇ X4))) = ((X0 ◇ X3) ◇ (X5 ◇ (X3 ◇ X4))) := superpose eq181 eq1783 -- forward demodulation 1783,181
  have eq1797 (X0 X1 X4 X5 : G) : (X0 ◇ (X5 ◇ ((X1 ◇ X1) ◇ X4))) = ((X0 ◇ X4) ◇ X5) := superpose eq1572 eq1792 -- forward demodulation 1792,1572
  have eq3054 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK1))) := superpose eq129 eq1597 -- superposition 1597,129
  have eq3061 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ ((X0 ◇ X0) ◇ (sK1 ◇ (X1 ◇ X1))))) := superpose eq1737 eq3054 -- forward demodulation 3054,1737
  have eq3062 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ (sK1 ◇ (X1 ◇ X1))) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0)) := superpose eq1797 eq3061 -- forward demodulation 3061,1797
  have eq3063 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq1737 eq3062 -- forward demodulation 3062,1737
  have eq3064 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0)) := superpose eq1797 eq3063 -- forward demodulation 3063,1797
  have eq3065 (X0 X1 : G) : sK0 ≠ (sK0 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq181 eq3064 -- forward demodulation 3064,181
  have eq3066 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq85 eq3065 -- forward demodulation 3065,85
  subsumption eq3066 eq356

set_option maxHeartbeats 1500000 in
theorem Equation125133690_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation125133690 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X2) ◇ X2)) ◇ (X2 ◇ X3)) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X4) = ((((X1 ◇ X1) ◇ X0) ◇ ((X5 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X3) ◇ X3))) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X3) ◇ X3)))) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X3) ◇ X3)) ◇ X5)) := superpose eq6 eq6 -- superposition 6,6
    have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X4)) ◇ (X0 ◇ (X2 ◇ X3))) ◇ ((X2 ◇ X3) ◇ (((X5 ◇ X5) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X2) ◇ X2)))) = X4 := superpose eq6 eq6 -- superposition 6,6
    have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X3) ◇ X3)) ◇ X5)) ◇ (((X3 ◇ X4) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X3) ◇ X3))) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X3) ◇ X3)))) ◇ X0) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq13 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X4)) ◇ X0) ◇ ((X2 ◇ X3) ◇ (((X6 ◇ X6) ◇ (X2 ◇ (((X5 ◇ X5) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X2) ◇ X2)))) ◇ ((X3 ◇ X2) ◇ X2)))) = X4 := superpose eq6 eq9 -- superposition 9,6
    have eq33 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = ((((X3 ◇ X3) ◇ X0) ◇ (((X1 ◇ X2) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X0)) ◇ ((X2 ◇ X1) ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X0)) ◇ ((X2 ◇ X1) ◇ X1)))) ◇ X0) := superpose eq6 eq8 -- superposition 8,6
    have eq84 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X3 ◇ X4) ◇ (((X6 ◇ X6) ◇ (X3 ◇ (X5 ◇ (X3 ◇ X4)))) ◇ ((X4 ◇ X3) ◇ X3))) = ((((X1 ◇ X1) ◇ X0) ◇ ((((X3 ◇ X4) ◇ X5) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0)) ◇ ((X5 ◇ (X3 ◇ X4)) ◇ (X3 ◇ X4)))) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0)) ◇ ((X5 ◇ (X3 ◇ X4)) ◇ (X3 ◇ X4))))) ◇ X0) := superpose eq9 eq10 -- superposition 10,9
    have eq128 (X3 X4 X5 X6 : G) : ((X3 ◇ X4) ◇ (((X6 ◇ X6) ◇ (X3 ◇ (X5 ◇ (X3 ◇ X4)))) ◇ ((X4 ◇ X3) ◇ X3))) = ((X3 ◇ X4) ◇ X5) := superpose eq33 eq84 -- forward demodulation 84,33
    have eq166 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ (X0 ◇ (X2 ◇ (X0 ◇ X1)))) ◇ ((X1 ◇ X0) ◇ X0)) = ((((X3 ◇ X3) ◇ ((X0 ◇ X1) ◇ X2)) ◇ ((X5 ◇ (X0 ◇ X1)) ◇ (X0 ◇ X1))) ◇ ((X0 ◇ X1) ◇ X5)) := superpose eq128 eq6 -- superposition 6,128
    have eq189 (X0 X1 X2 X4 : G) : (((X4 ◇ X4) ◇ (X0 ◇ (X2 ◇ (X0 ◇ X1)))) ◇ ((X1 ◇ X0) ◇ X0)) = X2 := superpose eq6 eq166 -- forward demodulation 166,6
    have eq273 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X4 ◇ X4) ◇ ((X2 ◇ X3) ◇ X0)) ◇ X5) = (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) ◇ (((((X6 ◇ X6) ◇ (X2 ◇ (((X7 ◇ X7) ◇ (X2 ◇ X5)) ◇ ((X3 ◇ X2) ◇ X2)))) ◇ ((X3 ◇ X2) ◇ X2)) ◇ (X2 ◇ X3)) ◇ (X2 ◇ X3))) := superpose eq13 eq189 -- superposition 189,13
    have eq320 (X0 X1 X2 X3 X4 X5 X7 : G) : (((X4 ◇ X4) ◇ ((X2 ◇ X3) ◇ X0)) ◇ X5) = (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) ◇ ((((X7 ◇ X7) ◇ (X2 ◇ X5)) ◇ ((X3 ◇ X2) ◇ X2)) ◇ (X2 ◇ X3))) := superpose eq6 eq273 -- forward demodulation 273,6
    have eq324 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ ((X2 ◇ X3) ◇ X0)) ◇ X5) = (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) ◇ X5) := superpose eq6 eq320 -- forward demodulation 320,6
    have eq469 (X0 X1 X5 X6 : G) : (((X1 ◇ X1) ◇ X0) ◇ X5) = (((X6 ◇ X6) ◇ X0) ◇ X5) := superpose eq189 eq324 -- superposition 324,189
    have eq1195 (X0 X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ X1) = (((X4 ◇ X4) ◇ (X2 ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X3)))) ◇ ((X3 ◇ X2) ◇ X2)) := superpose eq469 eq189 -- superposition 189,469
    have eq1205 (X0 X1 X5 : G) : ((X0 ◇ X0) ◇ X1) = ((X5 ◇ X5) ◇ X1) := superpose eq189 eq1195 -- forward demodulation 1195,189
    have eq1638 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = (((X3 ◇ X3) ◇ (X1 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2)))) ◇ ((X2 ◇ X1) ◇ X1)) := superpose eq1205 eq189 -- superposition 189,1205
    have eq1645 (X0 X4 : G) : (X0 ◇ X0) = (X4 ◇ X4) := superpose eq189 eq1638 -- forward demodulation 1638,189
    have eq1938 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq1645 eq7 -- superposition 7,1645
    subsumption eq1938 eq1645
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X2) ◇ X2)) ◇ (X2 ◇ X3)) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq21 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X2) ◇ X2)) ◇ (X2 ◇ X3)) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq22 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X4) = ((((X1 ◇ X1) ◇ X0) ◇ ((X5 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X3) ◇ X3))) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X3) ◇ X3)))) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X3) ◇ X3)) ◇ X5)) := superpose eq7 eq7 -- superposition 7,7
  have eq24 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X2 ◇ X1) ◇ X1)) ◇ (X1 ◇ X2)) = X1 := superpose eq8 eq7 -- superposition 7,8
  have eq27 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X4)) ◇ (X0 ◇ (X2 ◇ X3))) ◇ ((X2 ◇ X3) ◇ (((X5 ◇ X5) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X2) ◇ X2)))) = X4 := superpose eq7 eq7 -- superposition 7,7
  have eq29 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X0 ◇ X0)) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq30 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X3) ◇ X3)) ◇ X5)) ◇ (((X3 ◇ X4) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X3) ◇ X3))) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X3) ◇ X3)))) ◇ X0) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq38 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X0 ◇ X0)) = X2 := superpose eq8 eq24 -- superposition 24,8
  have eq78 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq8 eq38 -- superposition 38,8
  have eq143 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X0 ◇ X0)) ◇ (X3 ◇ X3)) = X2 := superpose eq78 eq29 -- superposition 29,78
  have eq179 (X2 X3 : G) : (X2 ◇ (X3 ◇ X3)) = X2 := superpose eq38 eq143 -- forward demodulation 143,38
  have eq313 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq179 eq38 -- superposition 38,179
  have eq410 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ X2) = ((((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ (((X5 ◇ X5) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ (((X5 ◇ X5) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))))) ◇ ((((X5 ◇ X5) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) ◇ X4)) := superpose eq78 eq22 -- superposition 22,78
  have eq430 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = ((((X3 ◇ X3) ◇ X0) ◇ (((X1 ◇ X2) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X0)) ◇ ((X2 ◇ X1) ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X0)) ◇ ((X2 ◇ X1) ◇ X1)))) ◇ X0) := superpose eq7 eq22 -- superposition 22,7
  have eq445 (X0 X1 X3 X5 : G) : (X0 ◇ X1) = (((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ ((X1 ◇ X0) ◇ X0)) := superpose eq22 eq21 -- superposition 21,22
  have eq463 (X0 X1 X5 : G) : (X0 ◇ X1) = (((X5 ◇ X5) ◇ X0) ◇ ((X1 ◇ X0) ◇ X0)) := superpose eq179 eq445 -- forward demodulation 445,179
  have eq480 (X0 X1 X2 X5 : G) : ((X1 ◇ X1) ◇ X2) = (((X5 ◇ X5) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) := superpose eq21 eq410 -- forward demodulation 410,21
  have eq499 (X0 X1 X2 X5 : G) : ((X1 ◇ X1) ◇ X2) = (((X5 ◇ X5) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X1 ◇ X1))) := superpose eq179 eq480 -- forward demodulation 480,179
  have eq511 (X0 X1 X2 X5 : G) : ((X1 ◇ X1) ◇ X2) = (((X5 ◇ X5) ◇ (X0 ◇ X0)) ◇ X2) := superpose eq179 eq499 -- forward demodulation 499,179
  have eq512 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X2) = ((X1 ◇ X1) ◇ X2) := superpose eq78 eq511 -- forward demodulation 511,78
  have eq618 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X3 ◇ X4) ◇ (((X6 ◇ X6) ◇ (X3 ◇ (X5 ◇ (X3 ◇ X4)))) ◇ ((X4 ◇ X3) ◇ X3))) = ((((X1 ◇ X1) ◇ X0) ◇ ((((X3 ◇ X4) ◇ X5) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0)) ◇ ((X5 ◇ (X3 ◇ X4)) ◇ (X3 ◇ X4)))) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0)) ◇ ((X5 ◇ (X3 ◇ X4)) ◇ (X3 ◇ X4))))) ◇ X0) := superpose eq27 eq30 -- superposition 30,27
  have eq732 (X3 X4 X5 X6 : G) : ((X3 ◇ X4) ◇ (((X6 ◇ X6) ◇ (X3 ◇ (X5 ◇ (X3 ◇ X4)))) ◇ ((X4 ◇ X3) ◇ X3))) = ((X3 ◇ X4) ◇ X5) := superpose eq430 eq618 -- forward demodulation 618,430
  have eq896 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq512 eq15 -- superposition 15,512
  have eq931 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X1 ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3))) ◇ ((X0 ◇ X0) ◇ X1)) = X4 := superpose eq512 eq7 -- superposition 7,512
  have eq964 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ (X1 ◇ (X3 ◇ X3))) ◇ ((X0 ◇ X0) ◇ X1)) = X4 := superpose eq179 eq931 -- forward demodulation 931,179
  have eq1073 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X4 := superpose eq179 eq964 -- forward demodulation 964,179
  have eq1107 (X0 X1 X4 : G) : ((X4 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X4 := superpose eq313 eq1073 -- forward demodulation 1073,313
  have eq1433 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X0) ◇ X0) = ((((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ ((X4 ◇ X4) ◇ ((X3 ◇ X3) ◇ X0))) ◇ (X4 ◇ X4)) := superpose eq463 eq29 -- superposition 29,463
  have eq1439 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X0) ◇ X0) = (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ ((X4 ◇ X4) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq179 eq1433 -- forward demodulation 1433,179
  have eq1491 (X0 X1 X2 : G) : ((X1 ◇ X0) ◇ X0) = (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ X0) := superpose eq313 eq1439 -- forward demodulation 1439,313
  have eq1642 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ ((((X4 ◇ X4) ◇ X0) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ X0) = X3 := superpose eq313 eq7 -- superposition 7,313
  have eq1671 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X2 ◇ X2))) ◇ X0) = X3 := superpose eq179 eq1642 -- forward demodulation 1642,179
  have eq1717 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X0) = X3 := superpose eq179 eq1671 -- forward demodulation 1671,179
  have eq1739 (X0 X3 X4 : G) : ((X3 ◇ ((X4 ◇ X4) ◇ X0)) ◇ X0) = X3 := superpose eq313 eq1717 -- forward demodulation 1717,313
  have eq2559 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2)) = (((X3 ◇ X3) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq1107 eq463 -- superposition 463,1107
  have eq2560 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2)) = (X2 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq313 eq2559 -- forward demodulation 2559,313
  have eq3637 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X1 ◇ X0)) = (((X0 ◇ X1) ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)) := superpose eq1491 eq1107 -- superposition 1107,1491
  have eq3641 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) = (((X0 ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2) := superpose eq1491 eq1739 -- superposition 1739,1491
  have eq3642 (X0 X1 X2 X3 : G) : (X0 ◇ ((X1 ◇ X1) ◇ X2)) = ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) := superpose eq1739 eq3641 -- forward demodulation 3641,1739
  have eq3644 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X2 ◇ X2) ◇ (X1 ◇ X0)) := superpose eq1107 eq3637 -- forward demodulation 3637,1107
  have eq3817 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X3) = ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ (X1 ◇ (X3 ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq8 eq732 -- superposition 732,8
  have eq3844 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X3) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X1 ◇ (X3 ◇ (X1 ◇ X1)))) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq512 eq732 -- superposition 732,512
  have eq3958 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X3) = (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ (X1 ◇ (X3 ◇ (X1 ◇ X1))))) := superpose eq3642 eq3844 -- forward demodulation 3844,3642
  have eq3985 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X3) = (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ (X1 ◇ (X3 ◇ (X0 ◇ X0))))) := superpose eq3642 eq3817 -- forward demodulation 3817,3642
  have eq4102 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X3) = (((X0 ◇ X0) ◇ X1) ◇ ((X3 ◇ (X1 ◇ X1)) ◇ X1)) := superpose eq3644 eq3958 -- forward demodulation 3958,3644
  have eq4128 (X0 X1 X3 : G) : ((X0 ◇ X0) ◇ X3) = (((X0 ◇ X0) ◇ X1) ◇ ((X3 ◇ (X0 ◇ X0)) ◇ X1)) := superpose eq3644 eq3985 -- forward demodulation 3985,3644
  have eq4217 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X3) = (X1 ◇ ((X3 ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq2560 eq4102 -- forward demodulation 4102,2560
  have eq4230 (X0 X1 X3 : G) : ((X0 ◇ X0) ◇ X3) = (X1 ◇ ((X3 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq2560 eq4128 -- forward demodulation 4128,2560
  have eq4290 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X3) = (X1 ◇ (X3 ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq179 eq4217 -- forward demodulation 4217,179
  have eq4300 (X0 X1 X3 : G) : ((X0 ◇ X0) ◇ X3) = (X1 ◇ (X3 ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq179 eq4230 -- forward demodulation 4230,179
  have eq11891 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ (X3 ◇ X4)) ◇ (((X1 ◇ ((X0 ◇ X0) ◇ X3)) ◇ X3) ◇ X3)) ◇ ((X0 ◇ X0) ◇ X1)) = X4 := superpose eq4300 eq7 -- superposition 7,4300
  have eq11938 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ (X3 ◇ X4)) ◇ (X1 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X1)) = X4 := superpose eq1739 eq11891 -- forward demodulation 11891,1739
  have eq12066 (X0 X1 X3 X4 : G) : (((X4 ◇ X3) ◇ (X1 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X1)) = X4 := superpose eq3644 eq11938 -- forward demodulation 11938,3644
  have eq18443 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq12066 eq1739 -- superposition 1739,12066
  have eq19005 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq18443 eq896 -- superposition 896,18443
  have eq19159 (X0 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq4290 eq19005 -- forward demodulation 19005,4290
  subsumption eq19159 eq313

set_option maxHeartbeats 1500000 in
theorem Equation126413906_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation126413906 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X5)) ◇ (X1 ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0)) ◇ (X2 ◇ X3)))) ◇ ((X4 ◇ X2) ◇ X1)) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq9 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X2) = ((((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0)))) ◇ ((X2 ◇ X3) ◇ X1)) := superpose eq6 eq6 -- superposition 6,6
    have eq11 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ ((X3 ◇ (((X2 ◇ X2) ◇ ((X4 ◇ X1) ◇ X0)) ◇ (X2 ◇ X4))) ◇ X5)) ◇ ((X1 ◇ X2) ◇ X3)) ◇ X0) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq12 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X2) ◇ X3) = ((((X4 ◇ X4) ◇ X5) ◇ (X4 ◇ ((X3 ◇ X3) ◇ (X0 ◇ X5)))) ◇ ((X3 ◇ (((X2 ◇ X2) ◇ ((X6 ◇ X1) ◇ X0)) ◇ (X2 ◇ X6))) ◇ X4)) := superpose eq6 eq9 -- superposition 9,6
    have eq13 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X2) ◇ X3) ◇ X4) = ((((X5 ◇ X5) ◇ X6) ◇ (X5 ◇ ((X4 ◇ X4) ◇ ((X0 ◇ X1) ◇ X6)))) ◇ ((X4 ◇ (((X3 ◇ X3) ◇ X7) ◇ (X3 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ X7))))) ◇ X5)) := superpose eq9 eq9 -- superposition 9,9
    have eq15 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X2 ◇ ((X1 ◇ X1) ◇ ((X3 ◇ X0) ◇ X4))) ◇ X5) = ((((X6 ◇ X6) ◇ ((X1 ◇ X3) ◇ X2)) ◇ (X6 ◇ ((X5 ◇ X5) ◇ (X0 ◇ X1)))) ◇ ((X5 ◇ ((X2 ◇ X2) ◇ X4)) ◇ X6)) := superpose eq9 eq9 -- superposition 9,9
    have eq22 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X5) ◇ X3) = ((((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ (X2 ◇ ((X3 ◇ X3) ◇ X4))) ◇ ((X3 ◇ ((X1 ◇ X1) ◇ ((X5 ◇ X0) ◇ X4))) ◇ X2)) := superpose eq9 eq6 -- superposition 6,9
    have eq26 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X4 ◇ X2) = ((((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ (((X5 ◇ X5) ◇ ((X6 ◇ X7) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0)) ◇ (X2 ◇ X3)))) ◇ (X5 ◇ X6)))) ◇ ((X7 ◇ X5) ◇ X1)) := superpose eq6 eq8 -- superposition 8,6
    have eq502 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X4 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))))) ◇ X5) = ((X0 ◇ X4) ◇ X5) := superpose eq15 eq22 -- superposition 22,15
    have eq642 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X3 ◇ X3) ◇ ((X4 ◇ X5) ◇ ((X1 ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)))) ◇ X6) = ((((X7 ◇ X7) ◇ X2) ◇ (X7 ◇ ((X6 ◇ X6) ◇ ((X0 ◇ X1) ◇ X2)))) ◇ ((X6 ◇ X0) ◇ X7)) := superpose eq502 eq9 -- superposition 9,502
    have eq648 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((X3 ◇ X3) ◇ ((X4 ◇ X5) ◇ ((X1 ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)))) ◇ X6) ◇ X7) = ((((X8 ◇ X8) ◇ X9) ◇ (X8 ◇ ((X7 ◇ X7) ◇ (X2 ◇ X9)))) ◇ ((X7 ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X1) ◇ X2)) ◇ (X6 ◇ X0))) ◇ X8)) := superpose eq502 eq12 -- superposition 12,502
    have eq675 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X4) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2))) = ((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X2)) ◇ (X2 ◇ X0)) := superpose eq502 eq6 -- superposition 6,502
    have eq800 (X1 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X6) ◇ X7) = ((((X3 ◇ X3) ◇ ((X4 ◇ X5) ◇ ((X1 ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)))) ◇ X6) ◇ X7) := superpose eq12 eq648 -- forward demodulation 648,12
    have eq803 (X1 X3 X4 X5 X6 : G) : (X1 ◇ X6) = (((X3 ◇ X3) ◇ ((X4 ◇ X5) ◇ ((X1 ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)))) ◇ X6) := superpose eq9 eq642 -- forward demodulation 642,9
    have eq890 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X5 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0))))) = ((((X7 ◇ X7) ◇ X6) ◇ (X7 ◇ (((X8 ◇ X8) ◇ ((X9 ◇ X10) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)))) ◇ X3) ◇ ((X4 ◇ X5) ◇ X6)) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)))) ◇ X4)))) ◇ (X8 ◇ X9)))) ◇ ((X10 ◇ X8) ◇ X7)) := superpose eq502 eq26 -- superposition 26,502
    have eq1036 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X5 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0))))) = ((((X7 ◇ X7) ◇ X6) ◇ (X7 ◇ (((X8 ◇ X8) ◇ ((X9 ◇ X10) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)))) ◇ X3) ◇ ((X4 ◇ X5) ◇ X6)) ◇ (X3 ◇ X4)))) ◇ (X8 ◇ X9)))) ◇ ((X10 ◇ X8) ◇ X7)) := superpose eq803 eq890 -- forward demodulation 890,803
    have eq1055 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X5 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0))))) = ((((X7 ◇ X7) ◇ X6) ◇ (X7 ◇ (((X8 ◇ X8) ◇ ((X9 ◇ X10) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X5) ◇ X6)) ◇ (X3 ◇ X4)))) ◇ (X8 ◇ X9)))) ◇ ((X10 ◇ X8) ◇ X7)) := superpose eq800 eq1036 -- forward demodulation 1036,800
    have eq1065 (X0 X1 X2 X3 X5 : G) : (X5 ◇ X3) = (X5 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0))))) := superpose eq26 eq1055 -- forward demodulation 1055,26
    have eq1746 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X6 ◇ X6) ◇ ((X7 ◇ X8) ◇ ((X5 ◇ (X6 ◇ X7)) ◇ (X8 ◇ X6)))) = (((((X3 ◇ X1) ◇ (X3 ◇ X1)) ◇ ((X0 ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X4)) ◇ (X1 ◇ X2))) ◇ X5)) ◇ ((X3 ◇ X1) ◇ X0)) ◇ X4) := superpose eq1065 eq11 -- superposition 11,1065
    have eq1764 (X5 X6 X7 X8 : G) : ((X6 ◇ X6) ◇ ((X7 ◇ X8) ◇ ((X5 ◇ (X6 ◇ X7)) ◇ (X8 ◇ X6)))) = X5 := superpose eq11 eq1746 -- forward demodulation 1746,11
    have eq1806 (X0 X1 X2 X3 : G) : (((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X0))) ◇ X3) = ((((X2 ◇ (X1 ◇ X0)) ◇ (X2 ◇ (X1 ◇ X0))) ◇ X2) ◇ X3) := superpose eq13 eq22 -- superposition 22,13
    have eq1971 (X0 X1 X2 X3 X4 X5 : G) : (((X2 ◇ (X1 ◇ X0)) ◇ (X2 ◇ (X1 ◇ X0))) ◇ X2) = ((X3 ◇ X3) ◇ ((X4 ◇ X5) ◇ ((((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X0))) ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)))) := superpose eq1806 eq1764 -- superposition 1764,1806
    have eq1978 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X0))) = (((X2 ◇ (X1 ◇ X0)) ◇ (X2 ◇ (X1 ◇ X0))) ◇ X2) := superpose eq1764 eq1971 -- forward demodulation 1971,1764
    have eq2113 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2))) = X3 := superpose eq675 eq6 -- superposition 6,675
    have eq2179 (X0 X1 X2 : G) : (X1 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X1)))) = ((X1 ◇ X2) ◇ ((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X1)))) := superpose eq9 eq2113 -- superposition 2113,9
    have eq2211 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ (X1 ◇ ((X2 ◇ X2) ◇ X0))) ◇ ((X2 ◇ X1) ◇ X1)) := superpose eq2113 eq6 -- superposition 6,2113
    have eq2216 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X3) = ((((X4 ◇ X4) ◇ ((X2 ◇ X1) ◇ X1)) ◇ (X4 ◇ ((X3 ◇ X3) ◇ (X1 ◇ X2)))) ◇ ((X3 ◇ X0) ◇ X4)) := superpose eq2113 eq22 -- superposition 22,2113
    have eq2290 (X0 X1 : G) : ((X0 ◇ X1) ◇ (X1 ◇ X0)) = ((X1 ◇ X0) ◇ (((X1 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X1))) := superpose eq2211 eq803 -- superposition 803,2211
    have eq2319 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = (X1 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq2290 eq1065 -- superposition 1065,2290
    have eq2324 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = ((X1 ◇ X2) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0))) := superpose eq2290 eq2113 -- superposition 2113,2290
    have eq2327 (X0 X1 X2 X3 : G) : (X0 ◇ X2) = ((((X3 ◇ X3) ◇ (((X1 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X1))) ◇ (X3 ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X1) ◇ (X1 ◇ X0))))) ◇ ((X2 ◇ X1) ◇ X3)) := superpose eq2290 eq9 -- superposition 9,2290
    have eq2337 (X0 X1 X2 : G) : (X0 ◇ X2) = (((X0 ◇ X1) ◇ (((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ X1)) ◇ X2) := superpose eq2216 eq2327 -- forward demodulation 2327,2216
    have eq2338 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq2113 eq2324 -- forward demodulation 2324,2113
    have eq2401 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X0))) := superpose eq2338 eq2113 -- superposition 2113,2338
    have eq2467 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X2 ◇ X0)) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)) := superpose eq2401 eq6 -- superposition 6,2401
    have eq2578 (X0 : G) : ((X0 ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq2337 eq6 -- superposition 6,2337
    have eq2598 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)))) = ((X0 ◇ X4) ◇ (((X4 ◇ X0) ◇ (X4 ◇ X0)) ◇ X4)) := superpose eq2337 eq1764 -- superposition 1764,2337
    have eq2600 (X0 X4 : G) : ((X0 ◇ X4) ◇ (((X4 ◇ X0) ◇ (X4 ◇ X0)) ◇ X4)) = X0 := superpose eq1764 eq2598 -- forward demodulation 2598,1764
    have eq2618 (X0 X1 : G) : (X0 ◇ (X0 ◇ (X0 ◇ X0))) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ (X1 ◇ (X0 ◇ X0))))) := superpose eq2578 eq1764 -- superposition 1764,2578
    have eq2628 (X0 X1 X2 : G) : (X1 ◇ X0) = (((X1 ◇ X0) ◇ X2) ◇ ((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X0)))) := superpose eq1978 eq2600 -- superposition 2600,1978
    have eq2687 (X0 X1 X2 : G) : (X2 ◇ (X0 ◇ X1)) = (((X2 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) := superpose eq2628 eq2628 -- superposition 2628,2628
    have eq2692 (X0 X1 : G) : (X1 ◇ X0) = (((X1 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq2401 eq2628 -- superposition 2628,2401
    have eq2702 (X0 X1 X2 : G) : (X0 ◇ (X0 ◇ X1)) = ((((X2 ◇ X2) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X2 ◇ (X0 ◇ X1))) ◇ (((X0 ◇ X1) ◇ X1) ◇ X2)) := superpose eq2628 eq9 -- superposition 9,2628
    have eq2712 (X0 X1 : G) : (X0 ◇ (X0 ◇ X1)) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (((X0 ◇ X1) ◇ X1) ◇ (X0 ◇ X1))) := superpose eq2467 eq2702 -- forward demodulation 2702,2467
    have eq2720 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq2692 eq2113 -- superposition 2113,2692
    have eq2724 (X0 X1 : G) : (X0 ◇ X1) = ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq2692 eq1764 -- superposition 1764,2692
    have eq2745 (X0 : G) : ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X0 := superpose eq2720 eq6 -- superposition 6,2720
    have eq2751 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ (X0 ◇ X0)) ◇ X0) := superpose eq2720 eq2401 -- superposition 2401,2720
    have eq2753 (X0 X1 X2 X3 : G) : ((X0 ◇ (X0 ◇ X3)) ◇ (X3 ◇ X0)) = ((X1 ◇ X2) ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3))) := superpose eq2720 eq675 -- superposition 675,2720
    have eq2756 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) := superpose eq2720 eq6 -- superposition 6,2720
    have eq2760 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X2) ◇ (X0 ◇ (X2 ◇ (X0 ◇ X0))))) ◇ X1) := superpose eq2720 eq803 -- superposition 803,2720
    have eq2775 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (X0 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq2720 eq2401 -- superposition 2401,2720
    have eq2776 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (X0 ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq2712 eq2775 -- forward demodulation 2775,2712
    have eq2778 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = ((X0 ◇ (X0 ◇ (X0 ◇ X0))) ◇ X1) := superpose eq2618 eq2760 -- forward demodulation 2760,2618
    have eq2838 (X0 : G) : ((X0 ◇ (X0 ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq2751 eq2600 -- superposition 2600,2751
    have eq2844 (X0 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq2778 eq2838 -- forward demodulation 2838,2778
    have eq2851 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ (X0 ◇ (X0 ◇ X0))) ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq2776 eq2844 -- forward demodulation 2844,2776
    have eq2853 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq2778 eq2851 -- forward demodulation 2851,2778
    have eq2855 (X0 : G) : (X0 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = X0 := superpose eq2179 eq2853 -- forward demodulation 2853,2179
    have eq2857 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq2319 eq2855 -- forward demodulation 2855,2319
    have eq2861 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X0 ◇ (X1 ◇ X0))) = ((((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ X0)) ◇ (X0 ◇ X2)) := superpose eq2857 eq675 -- superposition 675,2857
    have eq2924 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((X0 ◇ X1) ◇ (X0 ◇ (X1 ◇ X0))) := superpose eq2756 eq2861 -- forward demodulation 2861,2756
    have eq2950 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X1 ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) := superpose eq2724 eq2211 -- superposition 2211,2724
    have eq2953 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ X1) := superpose eq2745 eq2950 -- forward demodulation 2950,2745
    have eq3127 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X3 ◇ X0) ◇ X1)) ◇ (X2 ◇ (X3 ◇ X0)))) = X0 := superpose eq2953 eq2113 -- superposition 2113,2953
    have eq3134 (X0 X3 : G) : ((X0 ◇ (X0 ◇ (X3 ◇ X0))) ◇ ((X3 ◇ X0) ◇ X0)) = X0 := superpose eq2753 eq3127 -- forward demodulation 3127,2753
    have eq3190 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ (((X1 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq3134 eq803 -- superposition 803,3134
    have eq3191 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ (X1 ◇ (X0 ◇ X0))) := superpose eq2687 eq3190 -- forward demodulation 3190,2687
    have eq3220 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) := superpose eq3191 eq2211 -- superposition 2211,3191
    have eq3264 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) = ((X1 ◇ X1) ◇ X1) := superpose eq2745 eq3220 -- forward demodulation 3220,2745
    have eq3278 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = ((X0 ◇ (X0 ◇ (X0 ◇ X0))) ◇ X1) := superpose eq2776 eq3264 -- forward demodulation 3264,2776
    have eq3280 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = ((X1 ◇ X1) ◇ X1) := superpose eq3191 eq3278 -- forward demodulation 3278,3191
    have eq3303 (X0 X1 : G) : ((X1 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X1 := superpose eq3280 eq2600 -- superposition 2600,3280
    have eq3329 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ X1) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (X1 ◇ X1)))) := superpose eq3280 eq2628 -- superposition 2628,3280
    have eq3361 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) := superpose eq2924 eq3329 -- forward demodulation 3329,2924
    have eq3383 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq3303 eq3361 -- forward demodulation 3361,3303
    have eq3506 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq3383 eq7 -- superposition 7,3383
    subsumption eq3506 eq3383
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq19 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ ((X2 ◇ X3) ◇ X4)) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) = X4 := superpose eq8 eq7 -- superposition 7,8
  have eq21 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X3)) ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1)) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq25 (X0 X1 X2 X3 : G) : (X2 ◇ X3) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) := superpose eq8 eq7 -- superposition 7,8
  have eq45 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = (((X0 ◇ X0) ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3)) := superpose eq8 eq19 -- superposition 19,8
  have eq97 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq45 eq45 -- superposition 45,45
  have eq99 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X1)) := superpose eq8 eq45 -- superposition 45,8
  have eq108 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) = X0 := superpose eq45 eq21 -- superposition 21,45
  have eq163 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X2 ◇ X2) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ (X4 ◇ X0))) ◇ X6)) ◇ ((X1 ◇ X4) ◇ X3)) ◇ (X0 ◇ X1)) = X6 := superpose eq25 eq19 -- superposition 19,25
  have eq166 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X3 ◇ X0))) = (((X5 ◇ X5) ◇ ((X1 ◇ X3) ◇ X2)) ◇ (X0 ◇ X1)) := superpose eq25 eq45 -- superposition 45,25
  have eq169 (X0 X1 X2 X3 X4 : G) : (X2 ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X3 ◇ X0))) = ((X2 ◇ (X1 ◇ X3)) ◇ (X0 ◇ X1)) := superpose eq99 eq166 -- forward demodulation 166,99
  have eq172 (X0 X1 X3 X4 X5 X6 : G) : (((X6 ◇ (X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ (X4 ◇ X0)))) ◇ ((X1 ◇ X4) ◇ X3)) ◇ (X0 ◇ X1)) = X6 := superpose eq99 eq163 -- forward demodulation 163,99
  have eq195 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ (X1 ◇ X3)) ◇ (X0 ◇ X1)) = (X2 ◇ ((X4 ◇ X4) ◇ (X3 ◇ X0))) := superpose eq99 eq169 -- forward demodulation 169,99
  have eq198 (X0 X1 X3 X4 X5 X6 : G) : (((X6 ◇ (X3 ◇ ((X5 ◇ X5) ◇ (X4 ◇ X0)))) ◇ ((X1 ◇ X4) ◇ X3)) ◇ (X0 ◇ X1)) = X6 := superpose eq99 eq172 -- forward demodulation 172,99
  have eq207 (X0 X1 X2 X3 : G) : ((X2 ◇ (X1 ◇ X3)) ◇ (X0 ◇ X1)) = (X2 ◇ (X0 ◇ X3)) := superpose eq99 eq195 -- forward demodulation 195,99
  have eq210 (X0 X1 X3 X4 X6 : G) : (((X6 ◇ (X3 ◇ (X0 ◇ X4))) ◇ ((X1 ◇ X4) ◇ X3)) ◇ (X0 ◇ X1)) = X6 := superpose eq99 eq198 -- forward demodulation 198,99
  have eq215 (X0 X1 X4 X6 : G) : ((X6 ◇ ((X1 ◇ X4) ◇ (X0 ◇ X4))) ◇ (X0 ◇ X1)) = X6 := superpose eq207 eq210 -- forward demodulation 210,207
  have eq219 (X0 X1 X6 : G) : ((X6 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X6 := superpose eq97 eq215 -- forward demodulation 215,97
  have eq221 (X0 X6 : G) : (X6 ◇ (X0 ◇ X0)) = X6 := superpose eq207 eq219 -- forward demodulation 219,207
  have eq271 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X2) = (((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X0)) := superpose eq221 eq45 -- superposition 45,221
  have eq272 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X2) = ((X3 ◇ X3) ◇ X2) := superpose eq97 eq271 -- forward demodulation 271,97
  have eq403 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq97 eq15 -- superposition 15,97
  have eq2518 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ X2) = (X0 ◇ (X2 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq108 eq97 -- superposition 97,108
  have eq4723 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq272 eq403 -- superposition 403,272
  have eq4845 (X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X1 ◇ X1) ◇ sK0)) := superpose eq2518 eq4723 -- forward demodulation 4723,2518
  have eq4980 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq99 eq4845 -- forward demodulation 4845,99
  subsumption eq4980 eq221

set_option maxHeartbeats 1500000 in
theorem Equation129417142_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation129417142 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ X3) ◇ (X2 ◇ X3)) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq8 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X3) ◇ X0)) = ((((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X3) ◇ X0)))) ◇ X4) ◇ ((X3 ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X3) ◇ X0))) ◇ X4)) := superpose eq6 eq6 -- superposition 6,6
    have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X4) ◇ X0)) ◇ X5)) ◇ X2)) ◇ (X4 ◇ X5)) ◇ X0) = X2 := superpose eq6 eq6 -- superposition 6,6
    have eq15 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X0)) = ((X0 ◇ X2) ◇ ((X0 ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X0))) ◇ X2)) := superpose eq6 eq8 -- superposition 8,6
    have eq36 (X0 X1 X2 X3 X4 X5 : G) : ((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X3)) ◇ (X5 ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ (((X4 ◇ X4) ◇ X5) ◇ X4)))) ◇ X4) = X3 := superpose eq15 eq9 -- superposition 9,15
    have eq37 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) ◇ (X3 ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)))) = X2 := superpose eq15 eq6 -- superposition 6,15
    have eq178 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))))) ◇ X0) = (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ X0) := superpose eq37 eq37 -- superposition 37,37
    have eq182 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = (X0 ◇ ((X2 ◇ X2) ◇ (X3 ◇ (((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)))) ◇ (((X0 ◇ X0) ◇ X3) ◇ X0))))) := superpose eq37 eq6 -- superposition 6,37
    have eq238 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X3 ◇ (((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ (X2 ◇ X2))))) ◇ X5)) = X2 := superpose eq182 eq6 -- superposition 6,182
    have eq247 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ (((X0 ◇ X0) ◇ (X3 ◇ (((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ X3) ◇ (X5 ◇ X5))))) ◇ (((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)))) ◇ ((X0 ◇ X0) ◇ X5)))) = X5 := superpose eq182 eq37 -- superposition 37,182
    have eq291 (X0 X1 X2 X3 X4 : G) : ((((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) ◇ X2)) ◇ X4) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X4)) = X2 := superpose eq178 eq6 -- superposition 6,178
    have eq457 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)))) ◇ X0)) = ((X0 ◇ X4) ◇ (((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)))) ◇ X4)) := superpose eq6 eq291 -- superposition 291,6
    have eq645 (X0 X1 X2 X4 : G) : ((((((((X0 ◇ X0) ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0)) ◇ (X2 ◇ X2)) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0)) ◇ X4) ◇ (X1 ◇ X4)) = X0 := superpose eq36 eq6 -- superposition 6,36
    have eq1238 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)))) ◇ X1)) ◇ X4) ◇ (((X3 ◇ X3) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ X4)) = X0 := superpose eq457 eq645 -- superposition 645,457
    have eq1749 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ X1) = (X0 ◇ (((X4 ◇ X4) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3))) ◇ (((X2 ◇ X2) ◇ (X5 ◇ (((X2 ◇ X2) ◇ ((X6 ◇ X6) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X5) ◇ (X0 ◇ X0))))) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)))) ◇ ((X2 ◇ X2) ◇ X0))))) := superpose eq238 eq1238 -- superposition 1238,238
    have eq1797 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq247 eq1749 -- forward demodulation 1749,247
    have eq2133 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq1797 eq7 -- superposition 7,1797
    subsumption eq2133 eq1797
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ X3) ◇ (X2 ◇ X3)) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq21 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X3) ◇ X2)) ◇ X4) ◇ (X3 ◇ X4)) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq24 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq26 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X3 ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq37 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X3)) ◇ X4) ◇ ((X2 ◇ X2) ◇ X4)) = X3 := superpose eq8 eq21 -- superposition 21,8
  have eq38 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X3) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X4) ◇ (X3 ◇ X4)) := superpose eq21 eq21 -- superposition 21,21
  have eq44 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X2) = (((X0 ◇ X0) ◇ X3) ◇ (X2 ◇ X3)) := superpose eq8 eq21 -- superposition 21,8
  have eq55 (X2 X3 : G) : (X3 ◇ (X2 ◇ X2)) = X3 := superpose eq38 eq37 -- forward demodulation 37,38
  have eq70 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) := superpose eq8 eq24 -- superposition 24,8
  have eq81 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X3 ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq8 eq24 -- superposition 24,8
  have eq91 (X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X3 ◇ X3)) = X3 := superpose eq55 eq81 -- forward demodulation 81,55
  have eq95 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) := superpose eq55 eq70 -- forward demodulation 70,55
  have eq102 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) = X3 := superpose eq55 eq91 -- forward demodulation 91,55
  have eq173 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (((X0 ◇ X0) ◇ (X2 ◇ X2)) ◇ X0) := superpose eq26 eq26 -- superposition 26,26
  have eq179 (X0 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X2 ◇ X2)) ◇ X0)) = ((X0 ◇ X4) ◇ ((((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X2 ◇ X2)) ◇ X0)) ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X2 ◇ X2)) ◇ X0))) ◇ X4)) := superpose eq26 eq24 -- superposition 24,26
  have eq189 (X0 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X2 ◇ X2)) ◇ X0)) = ((X0 ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) := superpose eq95 eq179 -- forward demodulation 179,95
  have eq191 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = ((X0 ◇ X0) ◇ X0) := superpose eq55 eq173 -- forward demodulation 173,55
  have eq198 (X0 X3 X4 : G) : ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X0)) = ((X0 ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) := superpose eq55 eq189 -- forward demodulation 189,55
  have eq201 (X0 X3 X4 : G) : ((X0 ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) = X0 := superpose eq102 eq198 -- forward demodulation 198,102
  have eq375 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq191 eq15 -- superposition 15,191
  have eq537 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq191 eq375 -- superposition 375,191
  have eq889 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1))) = X2 := superpose eq44 eq102 -- superposition 102,44
  have eq968 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X3) = ((X2 ◇ X2) ◇ (X3 ◇ ((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X1)))) := superpose eq44 eq26 -- superposition 26,44
  have eq1095 (X1 X2 X3 : G) : (X1 ◇ X3) = ((X2 ◇ X2) ◇ (X3 ◇ X1)) := superpose eq102 eq968 -- forward demodulation 968,102
  have eq2246 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0))) ◇ X4) = ((((X5 ◇ X5) ◇ (X0 ◇ X1)) ◇ X6) ◇ (X4 ◇ X6)) := superpose eq38 eq38 -- superposition 38,38
  have eq2267 (X0 X1 X3 : G) : (X0 ◇ X1) = ((X0 ◇ X3) ◇ (X1 ◇ X3)) := superpose eq201 eq38 -- superposition 38,201
  have eq2310 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (X0 ◇ X2)) = ((((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ ((X5 ◇ X5) ◇ X2)) ◇ X0) := superpose eq201 eq38 -- superposition 38,201
  have eq2422 (X0 X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((X4 ◇ X4) ◇ sK1) ◇ sK2))) := superpose eq38 eq537 -- superposition 537,38
  have eq2441 (X0 X2 X4 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ (X0 ◇ (X2 ◇ X2))) ◇ sK0) ◇ sK2) ◇ (((X4 ◇ X4) ◇ sK1) ◇ sK2))) := superpose eq1095 eq2422 -- forward demodulation 2422,1095
  have eq2530 (X0 X1 X2 X4 X5 : G) : (X1 ◇ (X0 ◇ X2)) = (((X1 ◇ (X4 ◇ X4)) ◇ ((X5 ◇ X5) ◇ X2)) ◇ X0) := superpose eq1095 eq2310 -- forward demodulation 2310,1095
  have eq2573 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0))) ◇ X4) = (((X5 ◇ X5) ◇ (X0 ◇ X1)) ◇ X4) := superpose eq2267 eq2246 -- forward demodulation 2246,2267
  have eq2594 (X0 X2 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (X0 ◇ (X2 ◇ X2))) ◇ sK0) ◇ ((X4 ◇ X4) ◇ sK1))) := superpose eq2267 eq2441 -- forward demodulation 2441,2267
  have eq2674 (X0 X1 X2 X5 : G) : (X1 ◇ (X0 ◇ X2)) = ((X1 ◇ ((X5 ◇ X5) ◇ X2)) ◇ X0) := superpose eq55 eq2530 -- forward demodulation 2530,55
  have eq2711 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0))) ◇ X4) = ((X1 ◇ X0) ◇ X4) := superpose eq1095 eq2573 -- forward demodulation 2573,1095
  have eq2732 (X0 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X4 ◇ X4) ◇ sK1))) := superpose eq55 eq2594 -- forward demodulation 2594,55
  have eq2807 (X0 X1 X3 X4 : G) : ((X1 ◇ X0) ◇ X4) = (X1 ◇ (X4 ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq2674 eq2711 -- forward demodulation 2711,2674
  have eq2928 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ ((X3 ◇ X3) ◇ sK1))) := superpose eq44 eq2732 -- superposition 2732,44
  have eq2949 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1))) := superpose eq2807 eq2928 -- forward demodulation 2928,2807
  subsumption eq2949 eq889

set_option maxHeartbeats 1500000 in
theorem Equation147976527_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation147976527 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  let sKf3 : G := (sK1 ◇ sK1)
  let sKf4 : G := (sKf3 ◇ sK0)
  let sKf5 : G := (sKf4 ◇ sK2)
  let sKf6 : G := (sKf3 ◇ sK1)
  let sKf7 : G := (sKf6 ◇ sK2)
  let sKf8 : G := (sKf5 ◇ sKf7)
  let sKf9 : G := (sK1 ◇ sKf8)
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X1) ◇ X3)))) ◇ X3) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 8
  have eq9 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq8 ..) -- reorient equations 8
  have eq10 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 10
  have eq11 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 12
  have eq13 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 14
  have eq15 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 16
  have eq17 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 18
  have eq19 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 20
  have eq21 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sK0 ≠ sKf9 := mod_symm eq7 -- definition folding 7,21,19,17,15,9,13,11,9
  have eq23 (X0 X1 X2 : G) : ((sKf3 ◇ (sK1 ◇ (X0 ◇ (((X1 ◇ X1) ◇ sK1) ◇ X2)))) ◇ X2) = X0 := superpose eq9 eq6 -- superposition 6,9
  have eq24 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ ((sKf3 ◇ X0) ◇ X2)))) ◇ X2) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq25 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X1) ◇ X3))) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X1) ◇ X3)))) ◇ ((X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X1) ◇ X3))) ◇ (X4 ◇ X0))) ◇ X3) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq26 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X2 ◇ (X0 ◇ (((X3 ◇ X3) ◇ X2) ◇ (((X4 ◇ X4) ◇ X1) ◇ X5))))) = (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X5) := superpose eq6 eq6 -- superposition 6,6
  have eq27 (X0 X1 : G) : ((sKf3 ◇ (sK1 ◇ (X0 ◇ ((sKf3 ◇ sK1) ◇ X1)))) ◇ X1) = X0 := superpose eq9 eq23 -- superposition 23,9
  have eq33 (X0 X1 : G) : ((sKf3 ◇ (sK1 ◇ (X0 ◇ (sKf6 ◇ X1)))) ◇ X1) = X0 := superpose eq15 eq27 -- forward demodulation 27,15
  have eq34 (X0 : G) : ((sKf3 ◇ (sK1 ◇ (X0 ◇ sKf7))) ◇ sK2) = X0 := superpose eq17 eq33 -- superposition 33,17
  have eq38 (X0 X1 X2 X3 : G) : (sKf3 ◇ (sK1 ◇ (X0 ◇ (sKf6 ◇ (((X2 ◇ X2) ◇ X1) ◇ X3))))) = (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X3) := superpose eq33 eq6 -- superposition 6,33
  have eq46 (X0 X1 : G) : (((sK0 ◇ sK0) ◇ (sK0 ◇ (X0 ◇ (sKf4 ◇ X1)))) ◇ X1) = X0 := superpose eq11 eq24 -- superposition 24,11
  have eq50 (X0 X1 : G) : ((((sK1 ◇ (X0 ◇ sKf7)) ◇ (sK1 ◇ (X0 ◇ sKf7))) ◇ ((sK1 ◇ (X0 ◇ sKf7)) ◇ (X1 ◇ X0))) ◇ sK2) = X1 := superpose eq34 eq24 -- superposition 24,34
  have eq55 (X0 X1 X2 : G) : (sKf3 ◇ (sK1 ◇ (X0 ◇ (sKf6 ◇ ((sKf3 ◇ X1) ◇ X2))))) = (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2) := superpose eq33 eq24 -- superposition 24,33
  have eq61 (X0 X1 : G) : (sKf3 ◇ (sK1 ◇ ((X1 ◇ X0) ◇ (sKf6 ◇ ((sKf3 ◇ (sK1 ◇ (X0 ◇ sKf7))) ◇ sK2))))) = X1 := superpose eq55 eq50 -- forward demodulation 50,55
  have eq65 (X0 X1 : G) : (sKf3 ◇ (sK1 ◇ ((X1 ◇ X0) ◇ (sKf6 ◇ X0)))) = X1 := superpose eq34 eq61 -- forward demodulation 61,34
  have eq67 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X1) ◇ X3)))) = (sKf3 ◇ (sK1 ◇ (X0 ◇ (sKf6 ◇ X3)))) := superpose eq6 eq65 -- superposition 65,6
  have eq69 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ ((sKf3 ◇ X1) ◇ X2)))) = (sKf3 ◇ (sK1 ◇ (X0 ◇ (sKf6 ◇ X2)))) := superpose eq24 eq65 -- superposition 65,24
  have eq77 : sKf4 = (sKf3 ◇ (sK1 ◇ (sKf5 ◇ (sKf6 ◇ sK2)))) := superpose eq13 eq65 -- superposition 65,13
  have eq82 (X0 : G) : sK1 = (((sKf3 ◇ sKf3) ◇ (X0 ◇ X0)) ◇ (sKf6 ◇ sKf3)) := superpose eq65 eq6 -- superposition 6,65
  have eq86 : sKf4 = (sKf3 ◇ (sK1 ◇ (sKf5 ◇ sKf7))) := superpose eq17 eq77 -- forward demodulation 77,17
  have eq90 : sKf4 = (sKf3 ◇ (sK1 ◇ sKf8)) := superpose eq19 eq86 -- forward demodulation 86,19
  have eq92 : sKf4 = (sKf3 ◇ sKf9) := superpose eq21 eq90 -- forward demodulation 90,21
  have eq94 (X0 X1 : G) : (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ (X0 ◇ (sKf4 ◇ X1)))) ◇ X1) = X0 := superpose eq92 eq24 -- superposition 24,92
  have eq165 (X0 : G) : ((sKf3 ◇ sKf3) ◇ (X0 ◇ X0)) = ((sKf3 ◇ (sK1 ◇ sK1)) ◇ sKf3) := superpose eq82 eq33 -- superposition 33,82
  have eq168 (X0 : G) : ((sKf3 ◇ sKf3) ◇ (X0 ◇ X0)) = ((sKf3 ◇ sKf3) ◇ sKf3) := superpose eq9 eq165 -- forward demodulation 165,9
  have eq174 (X0 X1 : G) : (((sKf3 ◇ sKf3) ◇ (sKf3 ◇ (X0 ◇ ((sKf3 ◇ sKf3) ◇ sKf3)))) ◇ (X1 ◇ X1)) = X0 := superpose eq168 eq24 -- superposition 24,168
  have eq191 (X0 X1 : G) : ((sKf3 ◇ (sK1 ◇ (X0 ◇ (sKf6 ◇ sKf3)))) ◇ (X1 ◇ X1)) = X0 := superpose eq69 eq174 -- forward demodulation 174,69
  have eq579 (X0 X1 : G) : (X0 ◇ sKf3) = (X0 ◇ (X1 ◇ X1)) := superpose eq65 eq191 -- superposition 191,65
  have eq633 (X0 X1 : G) : (X1 ◇ sKf3) = (X1 ◇ ((X0 ◇ X0) ◇ sKf3)) := superpose eq579 eq579 -- superposition 579,579
  have eq644 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X0) ◇ X2) = (((X0 ◇ X0) ◇ (X0 ◇ sKf3)) ◇ X2) := superpose eq579 eq6 -- superposition 6,579
  have eq646 (X0 X1 : G) : ((sKf3 ◇ X0) ◇ X1) = (((X0 ◇ X0) ◇ (X0 ◇ sKf3)) ◇ X1) := superpose eq579 eq24 -- superposition 24,579
  have eq658 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X1) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ X5))))) = ((((X0 ◇ X0) ◇ sKf3) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X5) := superpose eq579 eq26 -- superposition 26,579
  have eq735 (X0 X2 X4 X5 : G) : ((((X0 ◇ X0) ◇ sKf3) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X5) = (sKf3 ◇ (sK1 ◇ (X2 ◇ (sKf6 ◇ (((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ X5))))) := superpose eq67 eq658 -- forward demodulation 658,67
  have eq745 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X0) ◇ X2) = ((sKf3 ◇ X0) ◇ X2) := superpose eq646 eq644 -- forward demodulation 644,646
  have eq769 (X0 X2 X4 X5 : G) : ((((X0 ◇ X0) ◇ sKf3) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X5) = (sKf3 ◇ (sK1 ◇ (X2 ◇ (sKf6 ◇ (((X4 ◇ X4) ◇ sKf3) ◇ X5))))) := superpose eq579 eq735 -- forward demodulation 735,579
  have eq781 (X0 X2 X5 : G) : ((((X0 ◇ X0) ◇ sKf3) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X5) = (((sKf3 ◇ sKf3) ◇ (sKf3 ◇ X2)) ◇ X5) := superpose eq38 eq769 -- forward demodulation 769,38
  have eq785 (X0 X2 X5 : G) : ((((X0 ◇ X0) ◇ sKf3) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X5) = ((sKf3 ◇ (sKf3 ◇ X2)) ◇ X5) := superpose eq745 eq781 -- forward demodulation 781,745
  have eq787 (X0 X2 X5 : G) : ((sKf3 ◇ (sKf3 ◇ X2)) ◇ X5) = (((sKf3 ◇ sKf3) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X5) := superpose eq745 eq785 -- forward demodulation 785,745
  have eq788 (X0 X2 X5 : G) : ((sKf3 ◇ (sKf3 ◇ X2)) ◇ X5) = ((sKf3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X5) := superpose eq745 eq787 -- forward demodulation 787,745
  have eq816 (X0 : G) : sK1 = (((sKf3 ◇ sKf3) ◇ (((X0 ◇ X0) ◇ sKf3) ◇ sKf3)) ◇ (sKf6 ◇ sKf3)) := superpose eq633 eq82 -- superposition 82,633
  have eq872 (X0 : G) : sK1 = ((sKf3 ◇ (((X0 ◇ X0) ◇ sKf3) ◇ sKf3)) ◇ (sKf6 ◇ sKf3)) := superpose eq745 eq816 -- forward demodulation 816,745
  have eq914 : sK1 = ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ sKf3)) ◇ (sKf6 ◇ sKf3)) := superpose eq745 eq872 -- forward demodulation 872,745
  have eq943 : sK1 = ((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ (sKf6 ◇ sKf3)) := superpose eq788 eq914 -- forward demodulation 914,788
  have eq960 : sK1 = ((sKf3 ◇ sKf3) ◇ (sKf6 ◇ sKf3)) := superpose eq579 eq943 -- forward demodulation 943,579
  have eq1005 : sKf3 = (sKf3 ◇ (sK1 ◇ sK1)) := superpose eq960 eq65 -- superposition 65,960
  have eq1018 : sKf3 = (sKf3 ◇ sKf3) := superpose eq579 eq1005 -- forward demodulation 1005,579
  have eq2132 (X0 X1 : G) : (((((sK0 ◇ sK0) ◇ (sK0 ◇ (((X0 ◇ X0) ◇ (sK0 ◇ sK0)) ◇ (sKf4 ◇ (X1 ◇ sK0))))) ◇ ((sK0 ◇ sK0) ◇ (sK0 ◇ (((X0 ◇ X0) ◇ (sK0 ◇ sK0)) ◇ (sKf4 ◇ (X1 ◇ sK0)))))) ◇ ((X0 ◇ X0) ◇ (sK0 ◇ sK0))) ◇ (sKf4 ◇ (X1 ◇ sK0))) = X1 := superpose eq46 eq25 -- superposition 25,46
  have eq2133 (X0 X1 : G) : (((((sKf9 ◇ sKf9) ◇ (sKf9 ◇ (((X0 ◇ X0) ◇ (sKf9 ◇ sKf9)) ◇ (sKf4 ◇ (X1 ◇ sKf9))))) ◇ ((sKf9 ◇ sKf9) ◇ (sKf9 ◇ (((X0 ◇ X0) ◇ (sKf9 ◇ sKf9)) ◇ (sKf4 ◇ (X1 ◇ sKf9)))))) ◇ ((X0 ◇ X0) ◇ (sKf9 ◇ sKf9))) ◇ (sKf4 ◇ (X1 ◇ sKf9))) = X1 := superpose eq94 eq25 -- superposition 25,94
  have eq2203 (X0 X1 : G) : ((sKf3 ◇ ((X0 ◇ X0) ◇ (sKf9 ◇ sKf9))) ◇ (sKf4 ◇ (X1 ◇ sKf9))) = X1 := superpose eq745 eq2133 -- forward demodulation 2133,745
  have eq2204 (X0 X1 : G) : ((sKf3 ◇ ((X0 ◇ X0) ◇ (sK0 ◇ sK0))) ◇ (sKf4 ◇ (X1 ◇ sK0))) = X1 := superpose eq745 eq2132 -- forward demodulation 2132,745
  have eq2372 (X1 : G) : ((sKf3 ◇ (sKf3 ◇ (sKf9 ◇ sKf9))) ◇ (sKf4 ◇ (X1 ◇ sKf9))) = X1 := superpose eq788 eq2203 -- forward demodulation 2203,788
  have eq2373 (X1 : G) : ((sKf3 ◇ (sKf3 ◇ (sK0 ◇ sK0))) ◇ (sKf4 ◇ (X1 ◇ sK0))) = X1 := superpose eq788 eq2204 -- forward demodulation 2204,788
  have eq2536 (X1 : G) : ((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ (sKf4 ◇ (X1 ◇ sKf9))) = X1 := superpose eq579 eq2372 -- forward demodulation 2372,579
  have eq2537 (X1 : G) : ((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ (sKf4 ◇ (X1 ◇ sK0))) = X1 := superpose eq579 eq2373 -- forward demodulation 2373,579
  have eq2691 (X1 : G) : ((sKf3 ◇ sKf3) ◇ (sKf4 ◇ (X1 ◇ sKf9))) = X1 := superpose eq579 eq2536 -- forward demodulation 2536,579
  have eq2692 (X1 : G) : ((sKf3 ◇ sKf3) ◇ (sKf4 ◇ (X1 ◇ sK0))) = X1 := superpose eq579 eq2537 -- forward demodulation 2537,579
  have eq2792 (X1 : G) : (sKf3 ◇ (sKf4 ◇ (X1 ◇ sKf9))) = X1 := superpose eq1018 eq2691 -- forward demodulation 2691,1018
  have eq2793 (X1 : G) : (sKf3 ◇ (sKf4 ◇ (X1 ◇ sK0))) = X1 := superpose eq1018 eq2692 -- forward demodulation 2692,1018
  have eq2975 : sK0 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq579 eq2793 -- superposition 2793,579
  have eq3185 : sKf9 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq579 eq2792 -- superposition 2792,579
  have eq3202 : sK0 = sKf9 := superpose eq2975 eq3185 -- forward demodulation 3185,2975
  subsumption eq3202 eq22

set_option maxHeartbeats 1500000 in
theorem Equation147980899_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation147980899 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  let sKf3 : G := (sK1 ◇ sK1)
  let sKf4 : G := (sKf3 ◇ sK0)
  let sKf5 : G := (sKf4 ◇ sK2)
  let sKf6 : G := (sKf3 ◇ sK1)
  let sKf7 : G := (sKf6 ◇ sK2)
  let sKf8 : G := (sKf5 ◇ sKf7)
  let sKf9 : G := (sK1 ◇ sKf8)
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X3 ◇ X3) ◇ X2) ◇ X1)))) ◇ X1) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 8
  have eq9 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq8 ..) -- reorient equations 8
  have eq10 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 10
  have eq11 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 12
  have eq13 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 14
  have eq15 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 16
  have eq17 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 18
  have eq19 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 20
  have eq21 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sK0 ≠ sKf9 := mod_symm eq7 -- definition folding 7,21,19,17,15,9,13,11,9
  have eq23 (X0 X1 X2 : G) : ((sKf3 ◇ (X0 ◇ (X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ sK1)))) ◇ sK1) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq24 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ ((sKf3 ◇ X1) ◇ X0)))) ◇ X0) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq27 (X0 X1 : G) : ((sKf3 ◇ (X0 ◇ (X1 ◇ ((sKf3 ◇ X0) ◇ sK1)))) ◇ sK1) = X1 := superpose eq9 eq23 -- superposition 23,9
  have eq31 (X0 : G) : ((sKf3 ◇ (sK0 ◇ (X0 ◇ (sKf4 ◇ sK1)))) ◇ sK1) = X0 := superpose eq11 eq27 -- superposition 27,11
  have eq37 (X0 X1 : G) : ((sKf3 ◇ ((sK0 ◇ (X0 ◇ (sKf4 ◇ sK1))) ◇ (X1 ◇ X0))) ◇ sK1) = X1 := superpose eq31 eq27 -- superposition 27,31
  have eq41 (X0 X1 : G) : (((X0 ◇ X0) ◇ (sK0 ◇ (X1 ◇ (sKf4 ◇ X0)))) ◇ X0) = X1 := superpose eq11 eq24 -- superposition 24,11
  have eq42 (X0 X1 : G) : (((X0 ◇ X0) ◇ (sK1 ◇ (X1 ◇ (sKf6 ◇ X0)))) ◇ X0) = X1 := superpose eq15 eq24 -- superposition 24,15
  have eq69 (X0 : G) : ((sKf3 ◇ (sK0 ◇ X0)) ◇ sK1) = (((sKf4 ◇ sK1) ◇ (sKf4 ◇ sK1)) ◇ (sK0 ◇ (X0 ◇ (sKf4 ◇ (sKf4 ◇ sK1))))) := superpose eq41 eq31 -- superposition 31,41
  have eq77 (X0 : G) : (((sK2 ◇ sK2) ◇ (sK1 ◇ (X0 ◇ sKf7))) ◇ sK2) = X0 := superpose eq17 eq42 -- superposition 42,17
  have eq98 : sKf5 = (((sK2 ◇ sK2) ◇ (sK1 ◇ sKf8)) ◇ sK2) := superpose eq19 eq77 -- superposition 77,19
  have eq100 : sKf5 = (((sK2 ◇ sK2) ◇ sKf9) ◇ sK2) := superpose eq21 eq98 -- forward demodulation 98,21
  have eq127 : ((sK2 ◇ sK2) ◇ sKf9) = ((sKf3 ◇ ((sK0 ◇ (sK2 ◇ (sKf4 ◇ sK1))) ◇ sKf5)) ◇ sK1) := superpose eq100 eq37 -- superposition 37,100
  have eq132 : sKf4 = ((sKf3 ◇ ((sK0 ◇ (sK2 ◇ (sKf4 ◇ sK1))) ◇ sKf5)) ◇ sK1) := superpose eq13 eq37 -- superposition 37,13
  have eq138 : sKf4 = ((sK2 ◇ sK2) ◇ sKf9) := superpose eq132 eq127 -- forward demodulation 127,132
  have eq155 (X0 : G) : ((sKf3 ◇ (sKf9 ◇ (X0 ◇ (sKf4 ◇ sK1)))) ◇ sK1) = X0 := superpose eq138 eq23 -- superposition 23,138
  have eq161 (X0 : G) : (((sKf4 ◇ sK1) ◇ (sKf4 ◇ sK1)) ◇ (sK0 ◇ (X0 ◇ (sKf4 ◇ (sKf4 ◇ sK1))))) = ((sKf3 ◇ (sKf9 ◇ X0)) ◇ sK1) := superpose eq41 eq155 -- superposition 155,41
  have eq169 (X0 : G) : ((sKf3 ◇ (sK0 ◇ X0)) ◇ sK1) = ((sKf3 ◇ (sKf9 ◇ X0)) ◇ sK1) := superpose eq69 eq161 -- forward demodulation 161,69
  have eq263 (X0 : G) : (sKf3 ◇ (sKf9 ◇ X0)) = ((sKf3 ◇ ((sK0 ◇ (sK1 ◇ (sKf4 ◇ sK1))) ◇ ((sKf3 ◇ (sK0 ◇ X0)) ◇ sK1))) ◇ sK1) := superpose eq169 eq37 -- superposition 37,169
  have eq264 (X0 : G) : (sKf3 ◇ (sK0 ◇ X0)) = (sKf3 ◇ (sKf9 ◇ X0)) := superpose eq37 eq263 -- forward demodulation 263,37
  have eq274 (X0 : G) : sKf9 = (((X0 ◇ X0) ◇ (sKf3 ◇ (sK0 ◇ ((sKf3 ◇ sKf3) ◇ X0)))) ◇ X0) := superpose eq264 eq24 -- superposition 24,264
  have eq276 : sK0 = sKf9 := superpose eq24 eq274 -- forward demodulation 274,24
  subsumption eq276 eq22

set_option maxHeartbeats 1500000 in
theorem Equation149944702_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation149944702 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X0 ◇ (X2 ◇ X3)))) ◇ X3) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X4) ◇ (X0 ◇ (X4 ◇ X5))))) ◇ (X2 ◇ X0))) ◇ X5) = X2 := superpose eq6 eq6 -- superposition 6,6
    have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X0 ◇ (X3 ◇ (X4 ◇ X5))))) = (((X1 ◇ X1) ◇ (((((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X0 ◇ (X3 ◇ (X4 ◇ X5))))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X0 ◇ (X3 ◇ (X4 ◇ X5)))))) ◇ X4) ◇ X0)) ◇ X5) := superpose eq6 eq6 -- superposition 6,6
    have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ (((X0 ◇ X0) ◇ ((X6 ◇ X6) ◇ (((X7 ◇ X7) ◇ X8) ◇ (X7 ◇ (X8 ◇ X9))))) ◇ (X0 ◇ X7)))) ◇ (X4 ◇ X0)))) ◇ (X2 ◇ X4))) ◇ X9) = X2 := superpose eq8 eq8 -- superposition 8,8
    have eq27 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X2 ◇ (X3 ◇ ((((X0 ◇ X0) ◇ X4) ◇ (X0 ◇ (X4 ◇ X2))) ◇ X5))))) = (((X6 ◇ X6) ◇ X0) ◇ X5) := superpose eq6 eq9 -- superposition 9,6
    have eq59 (X0 X1 X2 X7 : G) : (((X0 ◇ X0) ◇ X1) ◇ X2) = (((X7 ◇ X7) ◇ X1) ◇ X2) := superpose eq27 eq27 -- superposition 27,27
    have eq273 (X0 X1 X2 X3 X4 : G) : (((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X1 ◇ X3)))) ◇ X3) = X2 := superpose eq59 eq6 -- superposition 6,59
    have eq940 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((X4 ◇ X4) ◇ X1) = (((X3 ◇ X3) ◇ (((((X4 ◇ X4) ◇ X1) ◇ ((X4 ◇ X4) ◇ X1)) ◇ ((X5 ◇ X5) ◇ (((X2 ◇ X2) ◇ ((X6 ◇ X6) ◇ (((X7 ◇ X7) ◇ ((X8 ◇ X8) ◇ (((X9 ◇ X9) ◇ X10) ◇ (X9 ◇ (X10 ◇ X11))))) ◇ (X7 ◇ X9)))) ◇ (X2 ◇ X7)))) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2))) ◇ X11) := superpose eq59 eq11 -- superposition 11,59
    have eq951 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (((X10 ◇ X10) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X7) ◇ (X6 ◇ (X7 ◇ X8))))) ◇ (X4 ◇ X6)))) ◇ (X2 ◇ X4)))) ◇ (X9 ◇ X2))) ◇ X8) = X9 := superpose eq59 eq11 -- superposition 11,59
    have eq991 (X0 X1 X4 : G) : ((X0 ◇ X0) ◇ X1) = ((X4 ◇ X4) ◇ X1) := superpose eq951 eq940 -- forward demodulation 940,951
    have eq1246 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = (((X3 ◇ X3) ◇ ((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2)))) ◇ X2) := superpose eq991 eq6 -- superposition 6,991
    have eq1258 (X0 X4 : G) : (X0 ◇ X0) = (X4 ◇ X4) := superpose eq273 eq1246 -- forward demodulation 1246,273
    have eq1598 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq1258 eq7 -- superposition 7,1258
    subsumption eq1598 eq1258
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  let sKf3 : G := (sK1 ◇ sK1)
  let sKf4 : G := (sKf3 ◇ sK0)
  let sKf5 : G := (sKf4 ◇ sK2)
  let sKf6 : G := (sKf3 ◇ sK1)
  let sKf7 : G := (sKf6 ◇ sK2)
  let sKf8 : G := (sKf5 ◇ sKf7)
  let sKf9 : G := (sK1 ◇ sKf8)
  have eq7 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X0 ◇ (X2 ◇ X3)))) ◇ X3) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq10 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 10
  have eq11 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 12
  have eq13 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 14
  have eq15 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 16
  have eq17 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 18
  have eq19 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 20
  have eq21 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 22
  have eq23 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq22 ..) -- reorient equations 22
  have eq24 : sK0 ≠ sKf9 := mod_symm eq9 -- definition folding 9,23,21,19,17,11,15,13,11
  have eq32 (X0 : G) : (X0 ◇ X0) = sKf3 := superpose eq8 eq11 -- superposition 11,8
  have eq44 (X0 X1 X2 : G) : sK1 = (((X0 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ (sK1 ◇ (X1 ◇ X2)))) ◇ X2) := superpose eq11 eq7 -- superposition 7,11
  have eq52 (X0 X1 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ (X1 ◇ sKf3))) ◇ sK1) = X1 := superpose eq11 eq7 -- superposition 7,11
  have eq53 (X0 X1 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ (X1 ◇ sKf9))) ◇ sKf8) = X1 := superpose eq23 eq7 -- superposition 7,23
  have eq57 (X0 X1 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sKf5) ◇ (X1 ◇ sKf8))) ◇ sKf7) = X1 := superpose eq21 eq7 -- superposition 7,21
  have eq58 (X0 X1 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sKf6) ◇ (X1 ◇ sKf7))) ◇ sK2) = X1 := superpose eq19 eq7 -- superposition 7,19
  have eq59 (X0 X1 X2 : G) : (X1 ◇ X2) = (((X0 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ sKf3)) ◇ X2) := superpose eq32 eq7 -- superposition 7,32
  have eq66 (X1 X2 : G) : (X1 ◇ X2) = ((sKf3 ◇ ((sKf3 ◇ X1) ◇ sKf3)) ◇ X2) := superpose eq32 eq59 -- forward demodulation 59,32
  have eq67 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((sKf3 ◇ sKf6) ◇ (X1 ◇ sKf7))) ◇ sK2) = X1 := superpose eq32 eq58 -- forward demodulation 58,32
  have eq68 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((sKf3 ◇ sKf5) ◇ (X1 ◇ sKf8))) ◇ sKf7) = X1 := superpose eq32 eq57 -- forward demodulation 57,32
  have eq72 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((sKf3 ◇ sK1) ◇ (X1 ◇ sKf9))) ◇ sKf8) = X1 := superpose eq32 eq53 -- forward demodulation 53,32
  have eq73 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((sKf3 ◇ sK1) ◇ (X1 ◇ sKf3))) ◇ sK1) = X1 := superpose eq32 eq52 -- forward demodulation 52,32
  have eq81 (X1 X2 : G) : sK1 = ((sKf3 ◇ ((sKf3 ◇ X1) ◇ (sK1 ◇ (X1 ◇ X2)))) ◇ X2) := superpose eq32 eq44 -- forward demodulation 44,32
  have eq90 (X1 : G) : ((sKf3 ◇ ((sKf3 ◇ sKf6) ◇ (X1 ◇ sKf7))) ◇ sK2) = X1 := superpose eq32 eq67 -- forward demodulation 67,32
  have eq91 (X1 : G) : ((sKf3 ◇ ((sKf3 ◇ sKf5) ◇ (X1 ◇ sKf8))) ◇ sKf7) = X1 := superpose eq32 eq68 -- forward demodulation 68,32
  have eq95 (X0 X1 : G) : (((X0 ◇ X0) ◇ (sKf6 ◇ (X1 ◇ sKf9))) ◇ sKf8) = X1 := superpose eq17 eq72 -- forward demodulation 72,17
  have eq96 (X0 X1 : G) : (((X0 ◇ X0) ◇ (sKf6 ◇ (X1 ◇ sKf3))) ◇ sK1) = X1 := superpose eq17 eq73 -- forward demodulation 73,17
  have eq109 (X1 : G) : ((sKf3 ◇ (sKf6 ◇ (X1 ◇ sKf9))) ◇ sKf8) = X1 := superpose eq32 eq95 -- forward demodulation 95,32
  have eq110 (X1 : G) : ((sKf3 ◇ (sKf6 ◇ (X1 ◇ sKf3))) ◇ sK1) = X1 := superpose eq32 eq96 -- forward demodulation 96,32
  have eq152 : sKf9 = ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sKf8) := superpose eq32 eq109 -- superposition 109,32
  have eq166 : sKf3 = ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sK1) := superpose eq32 eq110 -- superposition 110,32
  have eq184 : sKf5 = ((sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sKf8)) ◇ sK2) := superpose eq21 eq90 -- superposition 90,21
  have eq203 : (sKf3 ◇ (sKf6 ◇ sKf3)) = ((sKf3 ◇ ((sKf3 ◇ sKf5) ◇ sKf9)) ◇ sKf7) := superpose eq152 eq91 -- superposition 91,152
  have eq204 : sK1 = ((sKf3 ◇ ((sKf3 ◇ sKf5) ◇ sKf9)) ◇ sKf7) := superpose eq23 eq91 -- superposition 91,23
  have eq208 : sK1 = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq204 eq203 -- forward demodulation 203,204
  have eq220 (X0 : G) : sKf3 = (((X0 ◇ X0) ◇ (((sKf3 ◇ sKf3) ◇ sKf6) ◇ sK1)) ◇ sKf3) := superpose eq208 eq7 -- superposition 7,208
  have eq223 (X0 : G) : sKf3 = (((X0 ◇ X0) ◇ ((sKf3 ◇ sKf6) ◇ sK1)) ◇ sKf3) := superpose eq32 eq220 -- forward demodulation 220,32
  have eq225 : sKf3 = ((sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sK1)) ◇ sKf3) := superpose eq32 eq223 -- forward demodulation 223,32
  have eq240 : ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sK1) = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sK1)) := superpose eq225 eq110 -- superposition 110,225
  have eq243 : sKf3 = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sK1)) := superpose eq166 eq240 -- forward demodulation 240,166
  have eq301 (X0 : G) : (sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) = ((sKf3 ◇ (sKf6 ◇ (X0 ◇ sKf9))) ◇ sKf8) := superpose eq66 eq109 -- superposition 109,66
  have eq302 (X0 : G) : (sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) = X0 := superpose eq109 eq301 -- forward demodulation 301,109
  have eq334 : sK0 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq13 eq302 -- superposition 302,13
  have eq336 : (sKf6 ◇ sKf3) = (sKf3 ◇ (sK1 ◇ sKf3)) := superpose eq208 eq302 -- superposition 302,208
  have eq344 (X0 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (sKf3 ◇ (X0 ◇ sKf3)) := superpose eq66 eq302 -- superposition 302,66
  have eq536 : sK1 = ((sKf3 ◇ ((sKf3 ◇ (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sK1))) ◇ (sK1 ◇ sKf3))) ◇ sKf3) := superpose eq225 eq81 -- superposition 81,225
  have eq562 (X0 : G) : (sKf3 ◇ sK1) = ((sKf3 ◇ X0) ◇ (sK1 ◇ (X0 ◇ sKf3))) := superpose eq81 eq302 -- superposition 302,81
  have eq577 (X0 : G) : sKf6 = ((sKf3 ◇ X0) ◇ (sK1 ◇ (X0 ◇ sKf3))) := superpose eq17 eq562 -- forward demodulation 562,17
  have eq593 : sK1 = (sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sK1))) ◇ (sK1 ◇ sKf3)) ◇ sKf3)) := superpose eq344 eq536 -- forward demodulation 536,344
  have eq610 : sK1 = (sKf3 ◇ (((sKf3 ◇ sKf3) ◇ (sK1 ◇ sKf3)) ◇ sKf3)) := superpose eq243 eq593 -- forward demodulation 593,243
  have eq613 : sK1 = (sKf3 ◇ ((sKf3 ◇ (sK1 ◇ sKf3)) ◇ sKf3)) := superpose eq32 eq610 -- forward demodulation 610,32
  have eq614 : sK1 = (sK1 ◇ sKf3) := superpose eq302 eq613 -- forward demodulation 613,302
  have eq615 : (sKf3 ◇ sK1) = (sKf6 ◇ sKf3) := superpose eq614 eq336 -- superposition 336,614
  have eq621 : sKf6 = (sKf6 ◇ sKf3) := superpose eq17 eq615 -- forward demodulation 615,17
  have eq628 : sK1 = (sKf3 ◇ sKf6) := superpose eq621 eq208 -- superposition 208,621
  have eq645 : sKf5 = ((sKf3 ◇ (sK1 ◇ sKf8)) ◇ sK2) := superpose eq628 eq184 -- superposition 184,628
  have eq660 : sKf5 = ((sKf3 ◇ sKf9) ◇ sK2) := superpose eq23 eq645 -- forward demodulation 645,23
  have eq844 (X0 X1 : G) : (sKf3 ◇ X1) = (((X0 ◇ X0) ◇ ((((sKf3 ◇ X1) ◇ (sKf3 ◇ X1)) ◇ sK1) ◇ sKf6)) ◇ (X1 ◇ sKf3)) := superpose eq577 eq7 -- superposition 7,577
  have eq848 (X0 X1 : G) : (sKf3 ◇ X1) = (((X0 ◇ X0) ◇ ((sKf3 ◇ sK1) ◇ sKf6)) ◇ (X1 ◇ sKf3)) := superpose eq32 eq844 -- forward demodulation 844,32
  have eq876 (X0 X1 : G) : (sKf3 ◇ X1) = (((X0 ◇ X0) ◇ (sKf6 ◇ sKf6)) ◇ (X1 ◇ sKf3)) := superpose eq17 eq848 -- forward demodulation 848,17
  have eq895 (X0 X1 : G) : (sKf3 ◇ X1) = (((X0 ◇ X0) ◇ sKf3) ◇ (X1 ◇ sKf3)) := superpose eq32 eq876 -- forward demodulation 876,32
  have eq904 (X1 : G) : (sKf3 ◇ X1) = ((sKf3 ◇ sKf3) ◇ (X1 ◇ sKf3)) := superpose eq32 eq895 -- forward demodulation 895,32
  have eq906 (X1 : G) : (sKf3 ◇ X1) = (sKf3 ◇ (X1 ◇ sKf3)) := superpose eq32 eq904 -- forward demodulation 904,32
  have eq950 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq906 eq302 -- superposition 302,906
  have eq951 (X0 X1 : G) : (X0 ◇ X1) = ((sKf3 ◇ (sKf3 ◇ X0)) ◇ X1) := superpose eq906 eq66 -- superposition 66,906
  have eq955 : sK0 = (sKf3 ◇ sKf4) := superpose eq906 eq334 -- superposition 334,906
  have eq964 (X0 X1 : G) : ((sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) ◇ X1) = ((X0 ◇ sKf3) ◇ X1) := superpose eq906 eq66 -- superposition 66,906
  have eq971 (X0 X1 : G) : (X0 ◇ X1) = ((X0 ◇ sKf3) ◇ X1) := superpose eq66 eq964 -- forward demodulation 964,66
  have eq1133 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ sKf3) ◇ (X2 ◇ X0))) ◇ (sKf3 ◇ X0)) = X2 := superpose eq950 eq7 -- superposition 7,950
  have eq1134 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X0))) ◇ (sKf3 ◇ X0)) = X2 := superpose eq971 eq1133 -- forward demodulation 1133,971
  have eq1152 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (sKf3 ◇ (X2 ◇ X0))) ◇ (sKf3 ◇ X0)) = X2 := superpose eq32 eq1134 -- forward demodulation 1134,32
  have eq1156 (X0 X2 : G) : ((sKf3 ◇ (sKf3 ◇ (X2 ◇ X0))) ◇ (sKf3 ◇ X0)) = X2 := superpose eq32 eq1152 -- forward demodulation 1152,32
  have eq1158 (X0 X2 : G) : ((X2 ◇ X0) ◇ (sKf3 ◇ X0)) = X2 := superpose eq951 eq1156 -- forward demodulation 1156,951
  have eq2389 : (sKf3 ◇ sKf9) = (sKf5 ◇ (sKf3 ◇ sK2)) := superpose eq660 eq1158 -- superposition 1158,660
  have eq2413 : sKf4 = (sKf5 ◇ (sKf3 ◇ sK2)) := superpose eq15 eq1158 -- superposition 1158,15
  have eq2504 : sKf4 = (sKf3 ◇ sKf9) := superpose eq2413 eq2389 -- forward demodulation 2389,2413
  have eq2623 : sKf9 = (sKf3 ◇ sKf4) := superpose eq2504 eq950 -- superposition 950,2504
  have eq2639 : sK0 = sKf9 := superpose eq955 eq2623 -- forward demodulation 2623,955
  subsumption eq2639 eq24

set_option maxHeartbeats 1500000 in
theorem Equation149948457_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation149948457 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  let sKf3 : G := (sK1 ◇ sK1)
  let sKf4 : G := (sKf3 ◇ sK0)
  let sKf5 : G := (sKf4 ◇ sK2)
  let sKf6 : G := (sKf3 ◇ sK1)
  let sKf7 : G := (sKf6 ◇ sK2)
  let sKf8 : G := (sKf5 ◇ sKf7)
  let sKf9 : G := (sK1 ◇ sKf8)
  have eq6 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ X2)))) ◇ X2) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 8
  have eq9 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq8 ..) -- reorient equations 8
  have eq10 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 10
  have eq11 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 12
  have eq13 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 14
  have eq15 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 16
  have eq17 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 18
  have eq19 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 20
  have eq21 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sK0 ≠ sKf9 := mod_symm eq7 -- definition folding 7,21,19,17,15,9,13,11,9
  have eq23 (X0 X1 : G) : ((sKf3 ◇ ((sKf3 ◇ sK1) ◇ (X0 ◇ (sK1 ◇ X1)))) ◇ X1) = X0 := superpose eq9 eq6 -- superposition 6,9
  have eq24 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ X2)))) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ X2))))) ◇ (((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ X2)))) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ X2))))) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ X2))))) ◇ (X3 ◇ X0))) ◇ X2) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq25 (X0 : G) : ((sKf3 ◇ ((sKf3 ◇ sK1) ◇ (X0 ◇ sKf3))) ◇ sK1) = X0 := superpose eq9 eq6 -- superposition 6,9
  have eq26 (X0 : G) : (((sK1 ◇ sK1) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ sKf9))) ◇ sKf8) = X0 := superpose eq21 eq6 -- superposition 6,21
  have eq27 (X0 : G) : (((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ (X0 ◇ sKf4))) ◇ sK0) = X0 := superpose eq11 eq6 -- superposition 6,11
  have eq28 (X0 : G) : (((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ (X0 ◇ sKf6))) ◇ sK1) = X0 := superpose eq15 eq6 -- superposition 6,15
  have eq31 (X0 : G) : (((sKf6 ◇ sKf6) ◇ (((sKf6 ◇ sKf6) ◇ sKf6) ◇ (X0 ◇ sKf7))) ◇ sK2) = X0 := superpose eq17 eq6 -- superposition 6,17
  have eq32 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ (X2 ◇ (X1 ◇ X3))))) = (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ X0)) ◇ X3) := superpose eq6 eq6 -- superposition 6,6
  have eq33 (X0 : G) : ((sKf3 ◇ ((sKf3 ◇ sK1) ◇ (X0 ◇ sKf9))) ◇ sKf8) = X0 := superpose eq9 eq26 -- forward demodulation 26,9
  have eq34 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ (X0 ◇ sKf3))) ◇ sK1) = X0 := superpose eq15 eq25 -- forward demodulation 25,15
  have eq35 (X0 X1 : G) : ((sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ X1)))) ◇ X1) = X0 := superpose eq15 eq23 -- forward demodulation 23,15
  have eq36 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ (X0 ◇ sKf9))) ◇ sKf8) = X0 := superpose eq15 eq33 -- forward demodulation 33,15
  have eq37 (X0 X1 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ sKf3)))) = ((sKf3 ◇ (sKf6 ◇ X0)) ◇ sK1) := superpose eq6 eq34 -- superposition 34,6
  have eq39 (X0 X1 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ sKf9)))) = ((sKf3 ◇ (sKf6 ◇ X0)) ◇ sKf8) := superpose eq6 eq36 -- superposition 36,6
  have eq43 (X0 X1 : G) : (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ (sK1 ◇ X1))))) = ((sKf3 ◇ (sKf6 ◇ X0)) ◇ X1) := superpose eq35 eq35 -- superposition 35,35
  have eq45 (X0 X1 X2 : G) : ((((sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ X1)))) ◇ (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ X1))))) ◇ ((((sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ X1)))) ◇ (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ X1))))) ◇ (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ X1))))) ◇ (X2 ◇ X0))) ◇ X1) = X2 := superpose eq35 eq6 -- superposition 6,35
  have eq46 (X0 X1 X2 : G) : (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ (X1 ◇ X2))))) = (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ X0)) ◇ X2) := superpose eq35 eq6 -- superposition 6,35
  have eq47 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ X0)) ◇ sK1) = (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ sKf3)))) := superpose eq35 eq34 -- superposition 34,35
  have eq49 (X0 X1 X2 : G) : (sKf3 ◇ (sKf6 ◇ ((X2 ◇ X0) ◇ (sK1 ◇ ((sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ X1)))) ◇ X1))))) = X2 := superpose eq46 eq45 -- forward demodulation 45,46
  have eq51 (X0 X2 : G) : (sKf3 ◇ (sKf6 ◇ ((X2 ◇ X0) ◇ (sK1 ◇ X0)))) = X2 := superpose eq35 eq49 -- forward demodulation 49,35
  have eq53 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ X2)))) = (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ X2)))) := superpose eq6 eq51 -- superposition 51,6
  have eq56 : sK1 = (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ sKf3))) := superpose eq9 eq51 -- superposition 51,9
  have eq57 : sK1 = (sKf3 ◇ (sKf6 ◇ (sKf9 ◇ sKf9))) := superpose eq21 eq51 -- superposition 51,21
  have eq58 : sKf3 = (sKf3 ◇ (sKf6 ◇ (sKf4 ◇ (sK1 ◇ sK0)))) := superpose eq11 eq51 -- superposition 51,11
  have eq59 : sKf3 = (sKf3 ◇ (sKf6 ◇ (sKf6 ◇ (sK1 ◇ sK1)))) := superpose eq15 eq51 -- superposition 51,15
  have eq60 (X0 X1 : G) : sKf3 = (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ (sKf6 ◇ ((X0 ◇ X1) ◇ (sK1 ◇ X1))))))) := superpose eq51 eq51 -- superposition 51,51
  have eq61 : sKf4 = (sKf3 ◇ (sKf6 ◇ (sKf5 ◇ (sK1 ◇ sK2)))) := superpose eq13 eq51 -- superposition 51,13
  have eq63 : sKf6 = (sKf3 ◇ (sKf6 ◇ (sKf7 ◇ (sK1 ◇ sK2)))) := superpose eq17 eq51 -- superposition 51,17
  have eq64 (X0 : G) : (sKf3 ◇ (sKf6 ◇ ((X0 ◇ sK1) ◇ sKf3))) = X0 := superpose eq9 eq51 -- superposition 51,9
  have eq65 (X0 : G) : (sKf3 ◇ (sKf6 ◇ ((X0 ◇ sKf8) ◇ sKf9))) = X0 := superpose eq21 eq51 -- superposition 51,21
  have eq70 : sKf3 = (sKf3 ◇ (sKf6 ◇ (sKf6 ◇ sKf3))) := superpose eq9 eq59 -- forward demodulation 59,9
  have eq74 : sKf3 = (sKf3 ◇ (sKf6 ◇ (sK1 ◇ (sK1 ◇ (sKf6 ◇ (sKf3 ◇ sKf3)))))) := superpose eq56 eq51 -- superposition 51,56
  have eq116 : sKf3 = (sKf3 ◇ (sKf6 ◇ (sKf6 ◇ (sK1 ◇ (sKf6 ◇ (sKf7 ◇ (sK1 ◇ sK2))))))) := superpose eq63 eq51 -- superposition 51,63
  have eq236 (X0 : G) : (((sKf3 ◇ (sKf6 ◇ X0)) ◇ sK1) ◇ sKf3) = X0 := superpose eq47 eq35 -- superposition 35,47
  have eq250 (X0 X1 : G) : ((X0 ◇ X1) ◇ (sK1 ◇ X1)) = ((X0 ◇ sK1) ◇ sKf3) := superpose eq51 eq236 -- superposition 236,51
  have eq251 (X0 : G) : ((X0 ◇ sK1) ◇ sKf3) = ((X0 ◇ sKf8) ◇ sKf9) := superpose eq65 eq236 -- superposition 236,65
  have eq252 : (sK1 ◇ (sK1 ◇ (sKf6 ◇ (sKf3 ◇ sKf3)))) = ((sKf3 ◇ sK1) ◇ sKf3) := superpose eq74 eq236 -- superposition 236,74
  have eq256 : (sKf4 ◇ (sK1 ◇ sK0)) = ((sKf3 ◇ sK1) ◇ sKf3) := superpose eq58 eq236 -- superposition 236,58
  have eq259 : (sKf7 ◇ (sK1 ◇ sK2)) = ((sKf6 ◇ sK1) ◇ sKf3) := superpose eq63 eq236 -- superposition 236,63
  have eq267 : (sKf4 ◇ (sK1 ◇ sK0)) = (sKf6 ◇ sKf3) := superpose eq15 eq256 -- forward demodulation 256,15
  have eq270 : (sKf6 ◇ sKf3) = (sK1 ◇ (sK1 ◇ (sKf6 ◇ (sKf3 ◇ sKf3)))) := superpose eq15 eq252 -- forward demodulation 252,15
  have eq332 (X0 X1 : G) : ((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ (X1 ◇ X0))) = (((sKf6 ◇ sKf6) ◇ (((sKf6 ◇ sKf6) ◇ sKf6) ◇ X1)) ◇ ((X0 ◇ sK1) ◇ sKf3)) := superpose eq64 eq32 -- superposition 32,64
  have eq383 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X2) ◇ X1)) = ((sKf3 ◇ (sKf6 ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (X0 ◇ (X2 ◇ sKf9))))))) ◇ sKf8) := superpose eq32 eq36 -- superposition 36,32
  have eq384 (X1 X2 : G) : ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X2) ◇ X1)) = ((sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sKf6 ◇ (X1 ◇ (sK1 ◇ (X2 ◇ sKf9))))))) ◇ sKf8) := superpose eq53 eq383 -- forward demodulation 383,53
  have eq435 (X0 X1 : G) : ((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ (X1 ◇ X0))) = (sKf3 ◇ (sKf6 ◇ (X1 ◇ (sK1 ◇ (sKf6 ◇ ((X0 ◇ sK1) ◇ sKf3)))))) := superpose eq46 eq332 -- forward demodulation 332,46
  have eq665 (X0 X1 : G) : (((X0 ◇ X1) ◇ sK1) ◇ sKf3) = (((X0 ◇ sK1) ◇ sKf3) ◇ (sK1 ◇ (sK1 ◇ X1))) := superpose eq250 eq250 -- superposition 250,250
  have eq668 (X0 : G) : (X0 ◇ (sK1 ◇ sK0)) = ((((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ (X0 ◇ sKf4))) ◇ sK1) ◇ sKf3) := superpose eq27 eq250 -- superposition 250,27
  have eq687 (X0 : G) : ((sKf3 ◇ sK1) ◇ sKf3) = (X0 ◇ (sK1 ◇ (sKf6 ◇ ((X0 ◇ sK1) ◇ sKf3)))) := superpose eq64 eq250 -- superposition 250,64
  have eq745 (X0 : G) : (sKf6 ◇ sKf3) = (X0 ◇ (sK1 ◇ (sKf6 ◇ ((X0 ◇ sK1) ◇ sKf3)))) := superpose eq15 eq687 -- forward demodulation 687,15
  have eq755 (X0 : G) : (X0 ◇ (sK1 ◇ sK0)) = ((sKf3 ◇ (sKf6 ◇ ((X0 ◇ sKf4) ◇ (sK1 ◇ (sKf3 ◇ sK1))))) ◇ sKf3) := superpose eq46 eq668 -- forward demodulation 668,46
  have eq773 (X0 : G) : (X0 ◇ (sK1 ◇ sK0)) = ((sKf3 ◇ (sKf6 ◇ ((X0 ◇ sKf4) ◇ (sK1 ◇ sKf6)))) ◇ sKf3) := superpose eq15 eq755 -- forward demodulation 755,15
  have eq812 : ((sK1 ◇ sK1) ◇ sKf3) = ((sKf6 ◇ sKf3) ◇ (sKf6 ◇ sKf3)) := superpose eq270 eq250 -- superposition 250,270
  have eq818 : (sKf3 ◇ sKf3) = ((sKf6 ◇ sKf3) ◇ (sKf6 ◇ sKf3)) := superpose eq9 eq812 -- forward demodulation 812,9
  have eq3774 (X0 X1 : G) : (X0 ◇ (sK1 ◇ (sK1 ◇ X1))) = ((((sKf3 ◇ (sKf6 ◇ X0)) ◇ X1) ◇ sK1) ◇ sKf3) := superpose eq43 eq236 -- superposition 236,43
  have eq4148 (X0 : G) : (((sKf3 ◇ X0) ◇ sK1) ◇ sKf3) = ((sKf6 ◇ sKf3) ◇ (sK1 ◇ (sK1 ◇ X0))) := superpose eq70 eq3774 -- superposition 3774,70
  have eq4159 (X0 : G) : (((sKf6 ◇ sKf3) ◇ sK1) ◇ sKf3) = (X0 ◇ (sK1 ◇ (sK1 ◇ (sK1 ◇ (sKf6 ◇ (((sKf3 ◇ (sKf6 ◇ X0)) ◇ sK1) ◇ sKf3)))))) := superpose eq745 eq3774 -- superposition 3774,745
  have eq4185 (X0 : G) : (((sKf6 ◇ sKf3) ◇ sK1) ◇ sKf3) = (X0 ◇ (sK1 ◇ (sK1 ◇ (sK1 ◇ (sKf6 ◇ X0))))) := superpose eq236 eq4159 -- forward demodulation 4159,236
  have eq4837 (X0 X1 : G) : ((X0 ◇ sKf3) ◇ (sK1 ◇ (sK1 ◇ X1))) = (((((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ (X0 ◇ sKf6))) ◇ X1) ◇ sK1) ◇ sKf3) := superpose eq28 eq665 -- superposition 665,28
  have eq4902 (X0 X1 : G) : ((X0 ◇ sKf3) ◇ (sK1 ◇ (sK1 ◇ X1))) = (((sKf3 ◇ (sKf6 ◇ ((X0 ◇ sKf6) ◇ (sK1 ◇ (sKf3 ◇ X1))))) ◇ sK1) ◇ sKf3) := superpose eq46 eq4837 -- forward demodulation 4837,46
  have eq4917 (X0 X1 : G) : ((X0 ◇ sKf3) ◇ (sK1 ◇ (sK1 ◇ X1))) = ((X0 ◇ sKf6) ◇ (sK1 ◇ (sKf3 ◇ X1))) := superpose eq236 eq4902 -- forward demodulation 4902,236
  have eq4950 (X0 : G) : ((X0 ◇ (sK1 ◇ sK0)) ◇ (sK1 ◇ sKf3)) = (((sKf3 ◇ (sKf6 ◇ ((X0 ◇ sKf4) ◇ (sK1 ◇ sKf6)))) ◇ sK1) ◇ sKf3) := superpose eq773 eq250 -- superposition 250,773
  have eq4951 (X0 : G) : ((X0 ◇ sKf4) ◇ (sK1 ◇ sKf6)) = ((X0 ◇ (sK1 ◇ sK0)) ◇ (sK1 ◇ sKf3)) := superpose eq236 eq4950 -- forward demodulation 4950,236
  have eq4982 : ((sKf6 ◇ sKf3) ◇ (sK1 ◇ sKf3)) = ((sKf4 ◇ sKf4) ◇ (sK1 ◇ sKf6)) := superpose eq267 eq4951 -- superposition 4951,267
  have eq5008 : ((sKf6 ◇ sK1) ◇ sKf3) = ((sKf4 ◇ sKf4) ◇ (sK1 ◇ sKf6)) := superpose eq250 eq4982 -- forward demodulation 4982,250
  have eq5023 : (sKf7 ◇ (sK1 ◇ sK2)) = ((sKf4 ◇ sKf4) ◇ (sK1 ◇ sKf6)) := superpose eq259 eq5008 -- forward demodulation 5008,259
  have eq5041 : (sKf4 ◇ sKf4) = ((sKf3 ◇ (sKf6 ◇ (sKf7 ◇ (sK1 ◇ sK2)))) ◇ sKf6) := superpose eq5023 eq35 -- superposition 35,5023
  have eq5062 : (sKf4 ◇ sKf4) = (sKf6 ◇ sKf6) := superpose eq63 eq5041 -- forward demodulation 5041,63
  have eq5085 (X0 : G) : (((sKf4 ◇ sKf4) ◇ (((sKf4 ◇ sKf4) ◇ sKf6) ◇ (X0 ◇ sKf7))) ◇ sK2) = X0 := superpose eq5062 eq31 -- superposition 31,5062
  have eq5089 : sKf6 = (((sKf3 ◇ (sKf4 ◇ sKf4)) ◇ sK1) ◇ sKf3) := superpose eq5062 eq236 -- superposition 236,5062
  have eq5348 : sKf5 = (((sKf4 ◇ sKf4) ◇ (((sKf4 ◇ sKf4) ◇ sKf6) ◇ sKf8)) ◇ sK2) := superpose eq19 eq5085 -- superposition 5085,19
  have eq5378 : (sKf3 ◇ (sKf6 ◇ (sKf5 ◇ (sK1 ◇ sK2)))) = ((sKf4 ◇ sKf4) ◇ (((sKf4 ◇ sKf4) ◇ sKf6) ◇ sKf8)) := superpose eq5348 eq51 -- superposition 51,5348
  have eq5382 : sKf4 = ((sKf4 ◇ sKf4) ◇ (((sKf4 ◇ sKf4) ◇ sKf6) ◇ sKf8)) := superpose eq61 eq5378 -- forward demodulation 5378,61
  have eq6778 (X0 : G) : sKf3 = (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ (sKf6 ◇ ((((sKf6 ◇ sKf3) ◇ sK1) ◇ sKf3) ◇ (sK1 ◇ (sK1 ◇ (sK1 ◇ (sK1 ◇ (sKf6 ◇ X0))))))))))) := superpose eq4185 eq60 -- superposition 60,4185
  have eq6835 (X0 : G) : sKf3 = (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ (sKf6 ◇ ((((sKf6 ◇ sKf3) ◇ (sK1 ◇ (sK1 ◇ (sKf6 ◇ X0)))) ◇ sK1) ◇ sKf3)))))) := superpose eq665 eq6778 -- forward demodulation 6778,665
  have eq6862 (X0 : G) : sKf3 = ((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ (X0 ◇ ((sKf6 ◇ sKf3) ◇ (sK1 ◇ (sK1 ◇ (sKf6 ◇ X0))))))) := superpose eq435 eq6835 -- forward demodulation 6835,435
  have eq6880 (X0 : G) : sKf3 = ((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ (X0 ◇ (((sKf3 ◇ (sKf6 ◇ X0)) ◇ sK1) ◇ sKf3)))) := superpose eq4148 eq6862 -- forward demodulation 6862,4148
  have eq6889 (X0 : G) : sKf3 = ((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ (X0 ◇ X0))) := superpose eq236 eq6880 -- forward demodulation 6880,236
  have eq6908 : sKf3 = ((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ sKf3)) := superpose eq9 eq6889 -- superposition 6889,9
  have eq7091 (X0 : G) : ((X0 ◇ sKf6) ◇ (sK1 ◇ sK1)) = ((X0 ◇ sKf3) ◇ (sK1 ◇ (sK1 ◇ (sKf6 ◇ (sKf3 ◇ sKf3))))) := superpose eq56 eq4917 -- superposition 4917,56
  have eq7142 (X0 : G) : ((X0 ◇ sKf6) ◇ (sK1 ◇ sK1)) = ((X0 ◇ sKf3) ◇ (sKf6 ◇ sKf3)) := superpose eq270 eq7091 -- forward demodulation 7091,270
  have eq7176 (X0 : G) : ((X0 ◇ sKf3) ◇ (sKf6 ◇ sKf3)) = ((X0 ◇ sKf6) ◇ sKf3) := superpose eq9 eq7142 -- forward demodulation 7142,9
  have eq7231 : (sKf3 ◇ sKf3) = ((sKf6 ◇ sKf6) ◇ sKf3) := superpose eq7176 eq818 -- superposition 818,7176
  have eq7269 : (sKf3 ◇ sKf3) = ((sKf4 ◇ sKf4) ◇ sKf3) := superpose eq5062 eq7231 -- forward demodulation 7231,5062
  have eq7325 : (sKf4 ◇ sKf4) = ((sKf3 ◇ (sKf6 ◇ (sKf3 ◇ sKf3))) ◇ sK1) := superpose eq7269 eq34 -- superposition 34,7269
  have eq7340 : sKf3 = (sKf4 ◇ sKf4) := superpose eq34 eq7325 -- forward demodulation 7325,34
  have eq7367 : sKf6 = (((sKf3 ◇ sKf3) ◇ sK1) ◇ sKf3) := superpose eq7340 eq5089 -- superposition 5089,7340
  have eq7370 : sKf4 = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sKf8)) := superpose eq7340 eq5382 -- superposition 5382,7340
  have eq8348 (X0 : G) : (sKf3 ◇ X0) = (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sK1 ◇ (sKf3 ◇ X0))))) := superpose eq6908 eq46 -- superposition 46,6908
  have eq8664 : sKf3 = (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sK1 ◇ sKf3)))) := superpose eq116 eq8348 -- superposition 8348,116
  have eq8674 (X0 : G) : sKf3 = ((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) := superpose eq8348 eq35 -- superposition 35,8348
  have eq8708 : sKf3 = ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sK1) := superpose eq47 eq8664 -- forward demodulation 8664,47
  have eq8753 (X0 : G) : sKf3 = (X0 ◇ X0) := superpose eq65 eq8674 -- superposition 8674,65
  have eq8771 : sKf3 = (sKf3 ◇ sKf3) := superpose eq116 eq8674 -- superposition 8674,116
  have eq8867 (X0 X1 X2 : G) : (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ (X1 ◇ X2))))) = ((sKf3 ◇ ((sKf3 ◇ X1) ◇ X0)) ◇ X2) := superpose eq8753 eq46 -- superposition 46,8753
  have eq8882 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ (X0 ◇ sKf9))) ◇ sKf8) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ sKf3)) := superpose eq8753 eq39 -- superposition 39,8753
  have eq8908 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ X0)) ◇ sK1) = (sKf3 ◇ ((sKf3 ◇ sKf3) ◇ (X0 ◇ sKf3))) := superpose eq8753 eq37 -- superposition 37,8753
  have eq8927 : ((sKf8 ◇ sK1) ◇ sKf3) = (sKf3 ◇ sKf9) := superpose eq8753 eq251 -- superposition 251,8753
  have eq8987 : sKf6 = ((sKf3 ◇ sK1) ◇ sKf3) := superpose eq8753 eq7367 -- superposition 7367,8753
  have eq9019 : sK1 = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq8753 eq57 -- superposition 57,8753
  have eq9025 : sKf6 = (sKf6 ◇ sKf3) := superpose eq15 eq8987 -- forward demodulation 8987,15
  have eq9068 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ X0)) ◇ sK1) = (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf3))) := superpose eq8771 eq8908 -- forward demodulation 8908,8771
  have eq9084 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ (X0 ◇ sKf9))) ◇ sKf8) = (sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) := superpose eq8753 eq8882 -- forward demodulation 8882,8753
  have eq9133 (X0 : G) : (sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) = X0 := superpose eq36 eq9084 -- forward demodulation 9084,36
  have eq9418 : sK1 = (sKf3 ◇ sKf6) := superpose eq9025 eq9019 -- superposition 9019,9025
  have eq9500 : sKf4 = (sKf3 ◇ (sK1 ◇ sKf8)) := superpose eq9418 eq7370 -- superposition 7370,9418
  have eq9528 : sKf4 = (sKf3 ◇ sKf9) := superpose eq21 eq9500 -- forward demodulation 9500,21
  have eq9560 (X0 : G) : ((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ (X0 ◇ sKf4))) = ((sKf3 ◇ (sKf6 ◇ X0)) ◇ sKf8) := superpose eq9528 eq39 -- superposition 39,9528
  have eq9578 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ X0)) ◇ sKf8) = (sKf3 ◇ ((sKf3 ◇ sKf3) ◇ (X0 ◇ sKf4))) := superpose eq8771 eq9560 -- forward demodulation 9560,8771
  have eq9586 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ X0)) ◇ sKf8) = (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf4))) := superpose eq8771 eq9578 -- forward demodulation 9578,8771
  have eq10161 : (sKf8 ◇ sK1) = ((sKf3 ◇ (sKf6 ◇ (sKf3 ◇ sKf9))) ◇ sK1) := superpose eq8927 eq34 -- superposition 34,8927
  have eq10188 : (sKf8 ◇ sK1) = (sKf3 ◇ (sKf3 ◇ ((sKf3 ◇ sKf9) ◇ sKf3))) := superpose eq9068 eq10161 -- forward demodulation 10161,9068
  have eq10206 : (sKf8 ◇ sK1) = (sKf3 ◇ sKf9) := superpose eq9133 eq10188 -- forward demodulation 10188,9133
  have eq10223 : sKf4 = (sKf8 ◇ sK1) := superpose eq9528 eq10206 -- forward demodulation 10206,9528
  have eq10248 : (sKf3 ◇ sKf9) = (sKf4 ◇ sKf3) := superpose eq10223 eq8927 -- superposition 8927,10223
  have eq10275 : sKf4 = (sKf4 ◇ sKf3) := superpose eq9528 eq10248 -- forward demodulation 10248,9528
  have eq10700 (X0 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (sKf3 ◇ (X0 ◇ sKf3)) := superpose eq9133 eq9133 -- superposition 9133,9133
  have eq10704 : sK0 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq11 eq9133 -- superposition 9133,11
  have eq10708 : sKf9 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq9528 eq9133 -- superposition 9133,9528
  have eq10720 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sK1) = (((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ ((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ (sKf3 ◇ X0)) ◇ X0)) := superpose eq9133 eq37 -- superposition 37,9133
  have eq10721 (X0 X1 : G) : ((((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ ((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ (sKf3 ◇ X0)) ◇ X0)) ◇ (((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ ((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ (sKf3 ◇ X0)) ◇ X0))) ◇ ((((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ ((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ (sKf3 ◇ X0)) ◇ X0)) ◇ (((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ ((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ (sKf3 ◇ X0)) ◇ X0))) ◇ (((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ ((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ (sKf3 ◇ X0)) ◇ X0))) ◇ (X1 ◇ sKf3))) ◇ sKf3) = X1 := superpose eq9133 eq24 -- superposition 24,9133
  have eq10738 (X0 X1 : G) : (sKf3 ◇ (sKf6 ◇ ((X1 ◇ sKf3) ◇ (sK1 ◇ ((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ ((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ (sKf3 ◇ X0)) ◇ X0)) ◇ sKf3))))) = X1 := superpose eq46 eq10721 -- forward demodulation 10721,46
  have eq10739 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sK1) = ((sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ ((sKf3 ◇ X0) ◇ sKf9))))))) ◇ sKf8) := superpose eq384 eq10720 -- forward demodulation 10720,384
  have eq10746 : sKf9 = (sKf3 ◇ sKf4) := superpose eq10275 eq10708 -- forward demodulation 10708,10275
  have eq10748 : sK0 = (sKf3 ◇ sKf4) := superpose eq10275 eq10704 -- forward demodulation 10704,10275
  have eq10793 (X0 X1 : G) : ((sKf3 ◇ ((sKf3 ◇ (((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ ((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ (sKf3 ◇ X0)) ◇ X0))) ◇ (X1 ◇ sKf3))) ◇ sKf3) = X1 := superpose eq8867 eq10738 -- forward demodulation 10738,8867
  have eq10794 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sK1) = (sKf3 ◇ (sKf3 ◇ ((sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ ((sKf3 ◇ X0) ◇ sKf9))))) ◇ sKf4))) := superpose eq9586 eq10739 -- forward demodulation 10739,9586
  have eq10831 (X0 X1 : G) : (sKf3 ◇ (((sKf3 ◇ (((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ ((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ (sKf3 ◇ X0)) ◇ X0))) ◇ (X1 ◇ sKf3)) ◇ sKf3)) = X1 := superpose eq10700 eq10793 -- forward demodulation 10793,10700
  have eq10832 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sK1) = (sKf3 ◇ (sKf3 ◇ (((sKf3 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ X0)) ◇ sKf9) ◇ sKf4))) := superpose eq8867 eq10794 -- forward demodulation 10794,8867
  have eq10859 (X0 X1 : G) : (sKf3 ◇ (((sKf3 ◇ ((sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ ((sKf3 ◇ X0) ◇ sKf9))))))) ◇ sKf8)) ◇ (X1 ◇ sKf3)) ◇ sKf3)) = X1 := superpose eq384 eq10831 -- forward demodulation 10831,384
  have eq10860 (X0 : G) : sKf3 = (sKf3 ◇ (sKf3 ◇ (((sKf3 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ X0)) ◇ sKf9) ◇ sKf4))) := superpose eq8708 eq10832 -- forward demodulation 10832,8708
  have eq10877 (X0 X1 : G) : (sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ (sKf3 ◇ ((sKf3 ◇ (sKf6 ◇ (X0 ◇ (sK1 ◇ ((sKf3 ◇ X0) ◇ sKf9))))) ◇ sKf4)))) ◇ (X1 ◇ sKf3)) ◇ sKf3)) = X1 := superpose eq9586 eq10859 -- forward demodulation 10859,9586
  have eq10886 (X0 X1 : G) : (sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ (sKf3 ◇ (((sKf3 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ X0)) ◇ sKf9) ◇ sKf4)))) ◇ (X1 ◇ sKf3)) ◇ sKf3)) = X1 := superpose eq8867 eq10877 -- forward demodulation 10877,8867
  have eq10890 (X1 : G) : (sKf3 ◇ (((sKf3 ◇ sKf3) ◇ (X1 ◇ sKf3)) ◇ sKf3)) = X1 := superpose eq10860 eq10886 -- forward demodulation 10886,10860
  have eq10893 (X1 : G) : (sKf3 ◇ ((sKf3 ◇ (X1 ◇ sKf3)) ◇ sKf3)) = X1 := superpose eq8771 eq10890 -- forward demodulation 10890,8771
  have eq10894 (X1 : G) : (X1 ◇ sKf3) = X1 := superpose eq9133 eq10893 -- forward demodulation 10893,9133
  have eq10903 : sKf3 = (((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ sK0)) ◇ sK0) := superpose eq10748 eq27 -- superposition 27,10748
  have eq10918 : sKf3 = (sKf3 ◇ (sKf6 ◇ (sK0 ◇ (sK1 ◇ (sKf3 ◇ sK0))))) := superpose eq46 eq10903 -- forward demodulation 10903,46
  have eq10930 : sKf3 = ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ sK0)) ◇ sK0) := superpose eq8867 eq10918 -- forward demodulation 10918,8867
  have eq10938 : sKf3 = ((sKf3 ◇ (sKf3 ◇ sK0)) ◇ sK0) := superpose eq8771 eq10930 -- forward demodulation 10930,8771
  have eq10943 : sKf3 = ((sKf3 ◇ sKf4) ◇ sK0) := superpose eq11 eq10938 -- forward demodulation 10938,11
  have eq10947 : sKf3 = (sKf9 ◇ sK0) := superpose eq10746 eq10943 -- forward demodulation 10943,10746
  have eq11003 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq10894 eq9133 -- superposition 9133,10894
  have eq11006 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ X0)) ◇ X2) = ((sKf3 ◇ sKf3) ◇ ((sKf3 ◇ sKf3) ◇ (X0 ◇ (sKf3 ◇ (X1 ◇ X2))))) := superpose eq10894 eq32 -- superposition 32,10894
  have eq11240 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ X0)) ◇ X2) = (sKf3 ◇ (sKf3 ◇ (X0 ◇ (sKf3 ◇ (X1 ◇ X2))))) := superpose eq8771 eq11006 -- forward demodulation 11006,8771
  have eq11339 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ X0)) ◇ X2) = (X0 ◇ (sKf3 ◇ (X1 ◇ X2))) := superpose eq11003 eq11240 -- forward demodulation 11240,11003
  have eq11404 (X0 X1 X2 : G) : ((sKf3 ◇ ((sKf3 ◇ X1) ◇ X0)) ◇ X2) = (X0 ◇ (sKf3 ◇ (X1 ◇ X2))) := superpose eq8753 eq11339 -- forward demodulation 11339,8753
  have eq11481 (X0 X1 : G) : sKf9 = (((((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ (X0 ◇ X1)))) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ (X0 ◇ X1))))) ◇ (((((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ (X0 ◇ X1)))) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ (X0 ◇ X1))))) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ (X0 ◇ X1))))) ◇ sKf3)) ◇ X1) := superpose eq10947 eq24 -- superposition 24,10947
  have eq11490 (X0 X1 : G) : sKf9 = (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sK1 ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ (X0 ◇ X1)))) ◇ X1))))) := superpose eq46 eq11481 -- forward demodulation 11481,46
  have eq11499 (X0 X1 : G) : sKf9 = ((sKf3 ◇ ((sKf3 ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ (X0 ◇ X1))))) ◇ sKf3)) ◇ X1) := superpose eq8867 eq11490 -- forward demodulation 11490,8867
  have eq11506 (X0 X1 : G) : sKf9 = (sKf3 ◇ (sKf3 ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ (X0 ◇ X1)))) ◇ X1))) := superpose eq11404 eq11499 -- forward demodulation 11499,11404
  have eq11512 (X0 X1 : G) : sKf9 = (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ (X0 ◇ X1)))) ◇ X1) := superpose eq11003 eq11506 -- forward demodulation 11506,11003
  have eq11518 : sK0 = sKf9 := superpose eq6 eq11512 -- forward demodulation 11512,6
  subsumption eq11518 eq22

set_option maxHeartbeats 1500000 in
theorem Equation149955111_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation149955111 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ (X1 ◇ X3)))) ◇ X3) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ (X1 ◇ X3)))) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ (X1 ◇ X3))))) ◇ (((X4 ◇ X4) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ (X1 ◇ X3))))) ◇ (X5 ◇ X0))) ◇ X3) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ (X0 ◇ (X3 ◇ (X1 ◇ X5))))) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ X0)) ◇ X5) := superpose eq6 eq6 -- superposition 6,6
    have eq35 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ X2)) ◇ X3) ◇ (X0 ◇ X3)) = X2 := superpose eq9 eq6 -- superposition 6,9
    have eq39 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ (X3 ◇ X4)) ◇ (X0 ◇ (X3 ◇ X4))))) = X2 := superpose eq9 eq6 -- superposition 6,9
    have eq70 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((X0 ◇ X3) ◇ (X1 ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X4) ◇ (X3 ◇ (X4 ◇ X6)))) ◇ X6))))) = X0 := superpose eq8 eq9 -- superposition 9,8
    have eq76 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((X0 ◇ X3) ◇ (X1 ◇ X3)))) = X0 := superpose eq6 eq70 -- forward demodulation 70,6
    have eq101 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ X0)) = (((X4 ◇ X4) ◇ (((X6 ◇ X6) ◇ X4) ◇ (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X1) ◇ X0)) ◇ (X4 ◇ X5)))) ◇ X5) := superpose eq35 eq9 -- superposition 9,35
    have eq106 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ X0)) = ((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X1) ◇ X0)) := superpose eq6 eq101 -- forward demodulation 101,6
    have eq134 (X0 X1 X3 X4 : G) : ((X0 ◇ X3) ◇ (X1 ◇ X3)) = ((X0 ◇ X4) ◇ (X1 ◇ X4)) := superpose eq76 eq35 -- superposition 35,76
    have eq272 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ ((X5 ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))))) = X5 := superpose eq134 eq76 -- superposition 76,134
    have eq784 (X0 X1 X2 : G) : (X2 ◇ X2) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq106 eq39 -- superposition 39,106
    have eq834 (X1 X2 : G) : (X1 ◇ X1) = (X2 ◇ X2) := superpose eq272 eq784 -- forward demodulation 784,272
    have eq1218 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq834 eq7 -- superposition 7,834
    subsumption eq1218 eq834
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ (X1 ◇ X3)))) ◇ X3) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq19 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X3 ◇ (X1 ◇ X4)))) ◇ X4) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq23 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X2 ◇ ((X1 ◇ X1) ◇ X3)))) ◇ X3) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq25 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X3 ◇ (X0 ◇ X0)))) ◇ X1) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq26 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ (X1 ◇ X3)))) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ (X1 ◇ X3))))) ◇ (((X4 ◇ X4) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ (X1 ◇ X3))))) ◇ (X5 ◇ X0))) ◇ X3) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq28 (X0 X1 X2 X3 : G) : (X1 ◇ X3) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ X0))) ◇ X3) := superpose eq8 eq7 -- superposition 7,8
  have eq29 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ (X0 ◇ (X3 ◇ (X1 ◇ X5))))) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ X0)) ◇ X5) := superpose eq7 eq7 -- superposition 7,7
  have eq35 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X3 ◇ ((X2 ◇ X2) ◇ X4)))) ◇ X4) = X3 := superpose eq8 eq19 -- superposition 19,8
  have eq41 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X4) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X0))) ◇ X4) := superpose eq8 eq19 -- superposition 19,8
  have eq58 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X0 ◇ X0)) ◇ X2) := superpose eq8 eq23 -- superposition 23,8
  have eq66 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X3 ◇ (X1 ◇ X1)))) ◇ (X2 ◇ X2)) = X3 := superpose eq8 eq25 -- superposition 25,8
  have eq77 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X0) ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (X0 ◇ (X2 ◇ X2)))) = X4 := superpose eq25 eq25 -- superposition 25,25
  have eq109 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ X1) = ((X0 ◇ X0) ◇ X1) := superpose eq28 eq23 -- superposition 23,28
  have eq129 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ X3) = ((X0 ◇ X0) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ X5))) := superpose eq28 eq25 -- superposition 25,28
  have eq130 (X0 X4 X5 : G) : ((X0 ◇ X0) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ X5))) = X0 := superpose eq25 eq129 -- forward demodulation 129,25
  have eq243 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ X2)) ◇ X3) ◇ (X0 ◇ X3)) = X2 := superpose eq29 eq23 -- superposition 23,29
  have eq246 (X0 X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ X4) = (((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2))) ◇ X3)) ◇ (X4 ◇ (X0 ◇ X3))) := superpose eq29 eq23 -- superposition 23,29
  have eq272 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ (X0 ◇ (X3 ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2))))))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ (X0 ◇ (X3 ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2))))))) ◇ sK1) ◇ sK2))) := superpose eq29 eq15 -- superposition 15,29
  have eq293 (X0 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ X4) = (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ (X4 ◇ (X0 ◇ X3))) := superpose eq28 eq246 -- forward demodulation 246,28
  have eq413 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((X0 ◇ X3) ◇ (X1 ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X4) ◇ (X3 ◇ (X4 ◇ X6)))) ◇ X6))))) = X0 := superpose eq26 eq29 -- superposition 29,26
  have eq427 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((X0 ◇ X3) ◇ (X1 ◇ X3)))) = X0 := superpose eq7 eq413 -- forward demodulation 413,7
  have eq1215 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3))) = X0 := superpose eq130 eq109 -- superposition 109,130
  have eq1327 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ X0)))) ◇ (X4 ◇ X4)) = X3 := superpose eq8 eq35 -- superposition 35,8
  have eq1933 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3))) = ((X0 ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)))) ◇ (((X4 ◇ X4) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)))) ◇ (X5 ◇ X5))) := superpose eq41 eq130 -- superposition 130,41
  have eq2032 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3))) = ((X0 ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)))) ◇ ((X2 ◇ X2) ◇ X0)) := superpose eq1327 eq1933 -- forward demodulation 1933,1327
  have eq2085 (X0 X2 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq1215 eq2032 -- forward demodulation 2032,1215
  have eq4936 (X0 X1 X2 X3 X4 X6 : G) : (X2 ◇ (X4 ◇ (X0 ◇ X3))) = (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ X2)) ◇ X3) ◇ X6) ◇ (X4 ◇ X6)) := superpose eq29 eq243 -- superposition 243,29
  have eq5495 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (X2 ◇ X3)) = (((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X4) ◇ ((X2 ◇ X3) ◇ X4)) := superpose eq293 eq243 -- superposition 243,293
  have eq5515 (X0 X1 X2 X3 : G) : (X2 ◇ X3) = (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3) := superpose eq293 eq41 -- superposition 41,293
  have eq5519 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ X2)) = X1 := superpose eq293 eq66 -- superposition 66,293
  have eq5570 (X1 X2 : G) : (X1 ◇ (X2 ◇ X2)) = X1 := superpose eq2085 eq5519 -- forward demodulation 5519,2085
  have eq5573 (X1 X2 X3 X4 : G) : (X1 ◇ (X2 ◇ X3)) = ((X1 ◇ X4) ◇ ((X2 ◇ X3) ◇ X4)) := superpose eq5515 eq5495 -- forward demodulation 5495,5515
  have eq5809 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X3) ◇ ((X1 ◇ X1) ◇ X3)))) = X2 := superpose eq8 eq427 -- superposition 427,8
  have eq5914 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ ((X0 ◇ X5) ◇ ((X4 ◇ X4) ◇ X5))) ◇ (X1 ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X0)))))) ◇ sK0) ◇ sK2) ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ ((X0 ◇ X5) ◇ ((X4 ◇ X4) ◇ X5))) ◇ (X1 ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X0)))))) ◇ sK1) ◇ sK2))) := superpose eq427 eq272 -- superposition 272,427
  have eq6012 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ ((X0 ◇ X5) ◇ ((X4 ◇ X4) ◇ X5))) ◇ (X1 ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ ((X0 ◇ X5) ◇ ((X4 ◇ X4) ◇ X5))) ◇ (X1 ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X0)))))) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq4936 eq5914 -- forward demodulation 5914,4936
  have eq6082 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X2 ◇ (X1 ◇ X1)))) = X2 := superpose eq5573 eq5809 -- forward demodulation 5809,5573
  have eq6138 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ ((X0 ◇ X5) ◇ ((X4 ◇ X4) ◇ X5))) ◇ (X1 ◇ ((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ ((X0 ◇ X5) ◇ ((X4 ◇ X4) ◇ X5))) ◇ (X1 ◇ ((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ X0)))))) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq5570 eq6012 -- forward demodulation 6012,5570
  have eq6182 (X0 X2 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X2)) = X2 := superpose eq5570 eq6082 -- forward demodulation 6082,5570
  have eq6215 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X0 ◇ (X4 ◇ X4))) ◇ (X1 ◇ ((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X0 ◇ (X4 ◇ X4))) ◇ (X1 ◇ ((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ X0)))))) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq5573 eq6138 -- forward demodulation 6138,5573
  have eq6271 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X0 ◇ (X4 ◇ X4))) ◇ (X1 ◇ X0)) ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X0 ◇ (X4 ◇ X4))) ◇ (X1 ◇ X0)))) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq6182 eq6215 -- forward demodulation 6215,6182
  have eq6295 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X0) ◇ (X1 ◇ X0)) ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X0) ◇ (X1 ◇ X0)))) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq5570 eq6271 -- forward demodulation 6271,5570
  have eq6302 (X0 X1 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X0) ◇ (X1 ◇ X0)) ◇ ((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq427 eq6295 -- forward demodulation 6295,427
  have eq6306 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X1 ◇ X0)) ◇ (((X3 ◇ X3) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq5570 eq6302 -- forward demodulation 6302,5570
  have eq8416 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ (((X2 ◇ X2) ◇ (X0 ◇ (X3 ◇ X3))) ◇ ((((X4 ◇ X4) ◇ X1) ◇ (X5 ◇ X5)) ◇ (X6 ◇ X6)))) = X0 := superpose eq77 eq41 -- superposition 41,77
  have eq8543 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (((X2 ◇ X2) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (((X4 ◇ X4) ◇ X1) ◇ (X5 ◇ X5)))) = X0 := superpose eq5570 eq8416 -- forward demodulation 8416,5570
  have eq8691 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (((X2 ◇ X2) ◇ (X0 ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X4) ◇ X1))) = X0 := superpose eq5570 eq8543 -- forward demodulation 8543,5570
  have eq8802 (X0 X1 X2 X4 : G) : (X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X4 ◇ X4) ◇ X1))) = X0 := superpose eq5570 eq8691 -- forward demodulation 8691,5570
  have eq9008 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ X2) ◇ (sK0 ◇ X2)) ◇ (((X1 ◇ X1) ◇ sK1) ◇ (X0 ◇ X0)))) := superpose eq8 eq6306 -- superposition 6306,8
  have eq9055 (X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ X2) ◇ (sK0 ◇ X2)) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq5570 eq9008 -- forward demodulation 9008,5570
  have eq9698 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ (sK0 ◇ (X1 ◇ X1))) ◇ ((((X0 ◇ X0) ◇ (sK0 ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X0) ◇ (sK0 ◇ (X1 ◇ X1)))) ◇ sK1))) := superpose eq58 eq9055 -- superposition 9055,58
  have eq9730 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq8802 eq9698 -- forward demodulation 9698,8802
  subsumption eq9730 eq5570

set_option maxHeartbeats 1500000 in
theorem Equation149955913_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation149955913 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  let sKf3 : G := (sK1 ◇ sK1)
  let sKf4 : G := (sKf3 ◇ sK0)
  let sKf5 : G := (sKf4 ◇ sK2)
  let sKf6 : G := (sKf3 ◇ sK1)
  let sKf7 : G := (sKf6 ◇ sK2)
  let sKf8 : G := (sKf5 ◇ sKf7)
  let sKf9 : G := (sK1 ◇ sKf8)
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ (X3 ◇ X2)))) ◇ X2) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 8
  have eq9 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq8 ..) -- reorient equations 8
  have eq10 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 10
  have eq11 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 12
  have eq13 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 14
  have eq15 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 16
  have eq17 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 18
  have eq19 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 20
  have eq21 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sK0 ≠ sKf9 := mod_symm eq7 -- definition folding 7,21,19,17,15,9,13,11,9
  have eq23 (X0 X1 X2 : G) : ((sKf3 ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X1 ◇ X0)))) ◇ X0) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq24 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ (X2 ◇ (X1 ◇ sK1)))) ◇ sK1) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq25 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ (((X2 ◇ X2) ◇ X4) ◇ (X0 ◇ (X4 ◇ X2))))) ◇ (X5 ◇ X0))) ◇ X2) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq26 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((sKf3 ◇ sK1) ◇ (X1 ◇ sKf3))) ◇ sK1) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq33 (X0 X1 X2 X3 X4 X5 : G) : ((X4 ◇ X4) ◇ ((((X3 ◇ X2) ◇ (X3 ◇ X2)) ◇ X5) ◇ (X0 ◇ (X5 ◇ (X3 ◇ X2))))) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X2) := superpose eq6 eq6 -- superposition 6,6
  have eq35 (X0 X1 : G) : (((X0 ◇ X0) ◇ (sKf6 ◇ (X1 ◇ sKf3))) ◇ sK1) = X1 := superpose eq15 eq26 -- forward demodulation 26,15
  have eq36 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ (X0 ◇ sKf3))) ◇ sK1) = X0 := superpose eq9 eq35 -- superposition 35,9
  have eq50 (X0 X1 : G) : ((sKf3 ◇ ((sKf3 ◇ X0) ◇ (X1 ◇ (X0 ◇ sK1)))) ◇ sK1) = X1 := superpose eq9 eq23 -- superposition 23,9
  have eq63 (X0 : G) : ((sKf3 ◇ (((sK2 ◇ sK2) ◇ sKf6) ◇ (X0 ◇ sKf7))) ◇ sK2) = X0 := superpose eq17 eq23 -- superposition 23,17
  have eq65 (X0 X1 X2 X3 : G) : ((sKf3 ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ X1) = (sKf3 ◇ ((((X2 ◇ X1) ◇ (X2 ◇ X1)) ◇ X3) ◇ (X0 ◇ (X3 ◇ (X2 ◇ X1))))) := superpose eq23 eq23 -- superposition 23,23
  have eq78 (X0 : G) : ((sKf3 ◇ (sKf4 ◇ (X0 ◇ (sK0 ◇ sK1)))) ◇ sK1) = X0 := superpose eq11 eq50 -- superposition 50,11
  have eq137 : sKf5 = ((sKf3 ◇ (((sK2 ◇ sK2) ◇ sKf6) ◇ sKf8)) ◇ sK2) := superpose eq19 eq63 -- superposition 63,19
  have eq144 (X0 X1 : G) : (((X0 ◇ X0) ◇ (sKf4 ◇ (X1 ◇ (sK0 ◇ sK1)))) ◇ sK1) = X1 := superpose eq11 eq24 -- superposition 24,11
  have eq174 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (sKf4 ◇ X0)) ◇ sK1) = (sKf3 ◇ ((((sK0 ◇ sK1) ◇ (sK0 ◇ sK1)) ◇ X2) ◇ (X0 ◇ (X2 ◇ (sK0 ◇ sK1))))) := superpose eq23 eq144 -- superposition 144,23
  have eq182 (X0 X1 : G) : ((sKf3 ◇ (((sK1 ◇ sK1) ◇ sK0) ◇ X0)) ◇ sK1) = (((X1 ◇ X1) ◇ (sKf4 ◇ X0)) ◇ sK1) := superpose eq65 eq174 -- forward demodulation 174,65
  have eq185 (X0 X1 : G) : ((sKf3 ◇ ((sKf3 ◇ sK0) ◇ X0)) ◇ sK1) = (((X1 ◇ X1) ◇ (sKf4 ◇ X0)) ◇ sK1) := superpose eq9 eq182 -- forward demodulation 182,9
  have eq187 (X0 X1 : G) : ((sKf3 ◇ (sKf4 ◇ X0)) ◇ sK1) = (((X1 ◇ X1) ◇ (sKf4 ◇ X0)) ◇ sK1) := superpose eq11 eq185 -- forward demodulation 185,11
  have eq249 (X0 : G) : ((sKf3 ◇ sKf5) ◇ sK1) = (((X0 ◇ X0) ◇ sKf5) ◇ sK1) := superpose eq13 eq187 -- superposition 187,13
  have eq333 (X0 X1 X2 X3 : G) : (sKf3 ◇ (((sK2 ◇ sK2) ◇ sKf6) ◇ sKf8)) = (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X3) ◇ (sK2 ◇ (X3 ◇ X1))))) ◇ sKf5)) ◇ X1) := superpose eq137 eq25 -- superposition 25,137
  have eq337 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ sKf5) = (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X3) ◇ (sK1 ◇ (X3 ◇ X1))))) ◇ ((sKf3 ◇ sKf5) ◇ sK1))) ◇ X1) := superpose eq249 eq25 -- superposition 25,249
  have eq338 (X0 X1 X2 X3 : G) : sK1 = (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X3) ◇ (sK1 ◇ (X3 ◇ X1))))) ◇ sKf3)) ◇ X1) := superpose eq9 eq25 -- superposition 25,9
  have eq342 (X0 X1 X2 X3 : G) : sKf4 = (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X3) ◇ (sK2 ◇ (X3 ◇ X1))))) ◇ sKf5)) ◇ X1) := superpose eq13 eq25 -- superposition 25,13
  have eq391 (X4 : G) : (sKf3 ◇ sKf5) = ((X4 ◇ X4) ◇ sKf5) := superpose eq25 eq337 -- forward demodulation 337,25
  have eq394 : sKf4 = (sKf3 ◇ (((sK2 ◇ sK2) ◇ sKf6) ◇ sKf8)) := superpose eq342 eq333 -- forward demodulation 333,342
  have eq470 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X3) ◇ (sKf5 ◇ (X3 ◇ X1))))) ◇ (sKf3 ◇ sKf5))) ◇ X1) := superpose eq391 eq25 -- superposition 25,391
  have eq474 (X4 : G) : sKf3 = (X4 ◇ X4) := superpose eq25 eq470 -- forward demodulation 470,25
  have eq502 (X0 : G) : (X0 ◇ sK1) = ((sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) ◇ sK1) := superpose eq474 eq50 -- superposition 50,474
  have eq504 : (sK0 ◇ sK1) = ((sKf3 ◇ (sKf4 ◇ sKf3)) ◇ sK1) := superpose eq474 eq78 -- superposition 78,474
  have eq507 : sKf3 = ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sK1) := superpose eq474 eq36 -- superposition 36,474
  have eq617 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X3) ◇ (sK1 ◇ (X3 ◇ X1))))) ◇ sKf3)) ◇ X1) = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq507 eq25 -- superposition 25,507
  have eq624 : sK1 = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq338 eq617 -- forward demodulation 617,338
  have eq634 : sKf3 = ((sKf3 ◇ (((sKf3 ◇ sKf3) ◇ sKf6) ◇ sK1)) ◇ sKf3) := superpose eq624 eq23 -- superposition 23,624
  have eq645 : sKf3 = ((sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sK1)) ◇ sKf3) := superpose eq474 eq634 -- forward demodulation 634,474
  have eq700 : sKf4 = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sKf8)) := superpose eq474 eq394 -- superposition 394,474
  have eq787 (X0 X1 X2 X3 : G) : (sKf3 ◇ (sKf4 ◇ sKf3)) = (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X3) ◇ (sK1 ◇ (X3 ◇ X1))))) ◇ (sK0 ◇ sK1))) ◇ X1) := superpose eq504 eq25 -- superposition 25,504
  have eq794 : sK0 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq25 eq787 -- forward demodulation 787,25
  have eq992 : ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sK1) = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sK1)) := superpose eq645 eq36 -- superposition 36,645
  have eq1003 : sKf3 = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sK1)) := superpose eq507 eq992 -- forward demodulation 992,507
  have eq1018 : sKf3 = ((sKf3 ◇ ((sKf3 ◇ (sKf3 ◇ sKf6)) ◇ sKf3)) ◇ sK1) := superpose eq1003 eq50 -- superposition 50,1003
  have eq1033 : sKf3 = ((sKf3 ◇ sKf6) ◇ sK1) := superpose eq502 eq1018 -- forward demodulation 1018,502
  have eq1059 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X3) ◇ (sK1 ◇ (X3 ◇ X1))))) ◇ sKf3)) ◇ X1) = (sKf3 ◇ sKf6) := superpose eq1033 eq25 -- superposition 25,1033
  have eq1066 : sK1 = (sKf3 ◇ sKf6) := superpose eq338 eq1059 -- forward demodulation 1059,338
  have eq1077 : sKf4 = (sKf3 ◇ (sK1 ◇ sKf8)) := superpose eq1066 eq700 -- superposition 700,1066
  have eq1095 : sKf4 = (sKf3 ◇ sKf9) := superpose eq21 eq1077 -- forward demodulation 1077,21
  have eq1494 (X0 X1 X2 X3 X4 : G) : (((X4 ◇ X4) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X3 ◇ (X1 ◇ X2)))) ◇ X2) = ((X0 ◇ X0) ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X3) ◇ sKf3)) := superpose eq474 eq33 -- superposition 33,474
  have eq1752 (X0 X1 X2 X3 X4 : G) : (((X4 ◇ X4) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X3 ◇ (X1 ◇ X2)))) ◇ X2) = ((X0 ◇ X0) ◇ ((sKf3 ◇ X3) ◇ sKf3)) := superpose eq474 eq1494 -- forward demodulation 1494,474
  have eq1949 (X1 X2 X3 X4 : G) : (sKf3 ◇ ((sKf3 ◇ X3) ◇ sKf3)) = (((X4 ◇ X4) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X3 ◇ (X1 ◇ X2)))) ◇ X2) := superpose eq474 eq1752 -- forward demodulation 1752,474
  have eq2110 (X3 : G) : (sKf3 ◇ ((sKf3 ◇ X3) ◇ sKf3)) = X3 := superpose eq6 eq1949 -- forward demodulation 1949,6
  have eq2662 : sKf9 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq1095 eq2110 -- superposition 2110,1095
  have eq2695 : sK0 = sKf9 := superpose eq794 eq2662 -- forward demodulation 2662,794
  subsumption eq2695 eq22

end HNAllLaws

#print axioms HNAllLaws.Equation125133544_implies_Equation42323216
#print axioms HNAllLaws.Equation125133690_implies_Equation42323216
#print axioms HNAllLaws.Equation126413906_implies_Equation42323216
#print axioms HNAllLaws.Equation129417142_implies_Equation42323216
#print axioms HNAllLaws.Equation147976527_implies_Equation42323216
#print axioms HNAllLaws.Equation147980899_implies_Equation42323216
#print axioms HNAllLaws.Equation149944702_implies_Equation42323216
#print axioms HNAllLaws.Equation149948457_implies_Equation42323216
#print axioms HNAllLaws.Equation149955111_implies_Equation42323216
#print axioms HNAllLaws.Equation149955913_implies_Equation42323216
