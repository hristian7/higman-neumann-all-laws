import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

set_option maxHeartbeats 1500000 in
theorem Equation90263396_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation90263396 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X2) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X1)) ◇ X2)) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X3)) ◇ X2) ◇ ((X3 ◇ X2) ◇ X2)) ◇ ((X3 ◇ X2) ◇ X2)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ X0) ◇ ((X3 ◇ X2) ◇ X2))) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq10 (X0 X1 X2 : G) : (((X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1))) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1))) ◇ (X0 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1)))) = X1 := superpose eq6 eq6 -- superposition 6,6
    have eq17 (X0 X1 X2 X3 X4 X5 : G) : (((((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)) ◇ X3)) ◇ (X4 ◇ X5)) ◇ X4) ◇ ((X5 ◇ X4) ◇ X4)) ◇ ((X5 ◇ X4) ◇ X4)) ◇ (X0 ◇ ((X5 ◇ X4) ◇ X4))) = X3 := superpose eq6 eq9 -- superposition 9,6
    have eq19 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ X3) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X3) ◇ (X0 ◇ X0))) ◇ (((X4 ◇ X4) ◇ X3) ◇ (X0 ◇ X0))))) ◇ (X3 ◇ (((X4 ◇ X4) ◇ X3) ◇ (X0 ◇ X0)))) ◇ (X0 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X3) ◇ (X0 ◇ X0))))) ◇ (X0 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X3) ◇ (X0 ◇ X0))))) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X2) ◇ (X0 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X3) ◇ (X0 ◇ X0)))))) = X6 := superpose eq10 eq9 -- superposition 9,10
    have eq37 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ (X3 ◇ ((X5 ◇ X4) ◇ X4))) ◇ ((((X6 ◇ X6) ◇ X7) ◇ ((X3 ◇ ((X5 ◇ X4) ◇ X4)) ◇ ((((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X0)) ◇ X0)) ◇ (X4 ◇ X5)) ◇ X4) ◇ ((X5 ◇ X4) ◇ X4)) ◇ ((X5 ◇ X4) ◇ X4)))) ◇ (X3 ◇ ((X5 ◇ X4) ◇ X4)))) = X7 := superpose eq17 eq6 -- superposition 6,17
    have eq141 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X6 ◇ X6) ◇ X0) ◇ ((X3 ◇ ((X4 ◇ X5) ◇ X5)) ◇ ((((((X7 ◇ X7) ◇ ((((X8 ◇ X8) ◇ X3) ◇ ((X3 ◇ ((X4 ◇ X5) ◇ X5)) ◇ (X3 ◇ ((X4 ◇ X5) ◇ X5)))) ◇ (X3 ◇ ((X4 ◇ X5) ◇ X5)))) ◇ (X5 ◇ X4)) ◇ X5) ◇ ((X4 ◇ X5) ◇ X5)) ◇ ((X4 ◇ X5) ◇ X5)))) ◇ (X3 ◇ ((X4 ◇ X5) ◇ X5))) = (((X1 ◇ X2) ◇ X2) ◇ ((X0 ◇ (X2 ◇ X1)) ◇ X2)) := superpose eq37 eq6 -- superposition 6,37
    have eq692 (X0 X1 X2 X3 X4 X5 : G) : (((X3 ◇ ((X4 ◇ X5) ◇ X5)) ◇ (X3 ◇ ((X4 ◇ X5) ◇ X5))) ◇ (((X0 ◇ X1) ◇ X1) ◇ ((X2 ◇ (X1 ◇ X0)) ◇ X1))) = X2 := superpose eq141 eq37 -- superposition 37,141
    have eq1322 (X0 X6 X7 X8 : G) : ((X0 ◇ X0) ◇ (((X6 ◇ X7) ◇ X7) ◇ ((X8 ◇ (X7 ◇ X6)) ◇ X7))) = X8 := superpose eq19 eq692 -- superposition 692,19
    have eq1674 (X0 X1 X4 : G) : ((X1 ◇ X1) ◇ X0) = ((X4 ◇ X4) ◇ X0) := superpose eq6 eq1322 -- superposition 1322,6
    have eq2401 (X0 X1 X2 X3 X4 X5 X6 : G) : (X6 ◇ X6) = (((X3 ◇ ((X4 ◇ X5) ◇ X5)) ◇ (X3 ◇ ((X4 ◇ X5) ◇ X5))) ◇ (((X2 ◇ X1) ◇ X1) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X1))) := superpose eq1674 eq692 -- superposition 692,1674
    have eq2405 (X0 X6 : G) : (X0 ◇ X0) = (X6 ◇ X6) := superpose eq692 eq2401 -- forward demodulation 2401,692
    have eq2641 (X0 : G) : (X0 ◇ X0) ≠ (sK0 ◇ sK0) := superpose eq2405 eq7 -- superposition 7,2405
    subsumption eq2641 eq2405
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := mod_symm (h40 ..)
  have eq9 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X2) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X1)) ◇ X2)) = X0 := mod_symm (h ..)
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq7 -- superposition 7,8
  have eq22 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (((X1 ◇ X2) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X2 ◇ X1)) ◇ X2)) := superpose eq8 eq9 -- superposition 9,8
  have eq24 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X0)) ◇ X1)) = X3 := superpose eq8 eq9 -- superposition 9,8
  have eq25 (X0 X1 X2 X3 X4 X5 : G) : (((((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X3)) ◇ X2) ◇ ((X3 ◇ X2) ◇ X2)) ◇ ((X3 ◇ X2) ◇ X2)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ X0) ◇ ((X3 ◇ X2) ◇ X2))) = X5 := superpose eq9 eq9 -- superposition 9,9
  have eq26 (X0 X1 X2 : G) : (((X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1))) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1))) ◇ (X0 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1)))) = X1 := superpose eq9 eq9 -- superposition 9,9
  have eq28 (X0 X1 X2 : G) : (((X1 ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))) = X1 := superpose eq8 eq9 -- superposition 9,8
  have eq51 (X0 X1 X2 X3 X4 X5 : G) : (X5 ◇ X5) = (((X3 ◇ X4) ◇ X4) ◇ (((((X0 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X0)) ◇ X1)) ◇ (X4 ◇ X3)) ◇ X4)) := superpose eq22 eq9 -- superposition 9,22
  have eq61 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) = X4 := superpose eq24 eq24 -- superposition 24,24
  have eq80 (X0 X1 X2 X3 : G) : (X1 ◇ X1) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3))) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X0)) := superpose eq22 eq24 -- superposition 24,22
  have eq84 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X0)) = X3 := superpose eq8 eq24 -- superposition 24,8
  have eq89 (X0 X1 X2 X3 X4 : G) : ((((X4 ◇ X4) ◇ X0) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)) = (((X1 ◇ X2) ◇ X2) ◇ ((X0 ◇ (X2 ◇ X1)) ◇ X2)) := superpose eq24 eq9 -- superposition 9,24
  have eq94 (X1 X3 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X3 ◇ X3)) := superpose eq84 eq80 -- forward demodulation 80,84
  have eq95 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X0)) ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X0)) ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq22 eq15 -- superposition 15,22
  have eq110 (X0 X1 X2 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) := superpose eq94 eq24 -- superposition 24,94
  have eq118 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1))) = X3 := superpose eq94 eq24 -- superposition 24,94
  have eq139 (X0 X1 X2 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) := superpose eq94 eq110 -- forward demodulation 110,94
  have eq293 (X0 X1 X2 : G) : (((X1 ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0)) = X1 := superpose eq8 eq28 -- superposition 28,8
  have eq687 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ X1)) = (X0 ◇ (X2 ◇ X2)) := superpose eq293 eq293 -- superposition 293,293
  have eq4463 (X0 X1 X2 X3 X4 : G) : (((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2))) ◇ (X4 ◇ X4)) = X1 := superpose eq687 eq84 -- superposition 84,687
  have eq4510 (X0 X1 X2 X3 : G) : (((X1 ◇ X0) ◇ X0) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X0)) = X1 := superpose eq84 eq26 -- superposition 26,84
  have eq20974 (X0 X1 X2 X3 : G) : ((X3 ◇ X2) ◇ X2) = ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X3)) ◇ X2) := superpose eq4510 eq25 -- superposition 25,4510
  have eq21225 (X0 X2 X3 : G) : ((X3 ◇ X2) ◇ X2) = (((X0 ◇ X0) ◇ (X2 ◇ X3)) ◇ X2) := superpose eq94 eq20974 -- forward demodulation 20974,94
  have eq21746 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (X1 ◇ X0)) = ((((X0 ◇ X1) ◇ X1) ◇ X1) ◇ ((((X3 ◇ X3) ◇ X1) ◇ (X4 ◇ X4)) ◇ X1)) := superpose eq21225 eq4510 -- superposition 4510,21225
  have eq21777 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X2 ◇ X2) ◇ (X1 ◇ X0)) := superpose eq4510 eq21746 -- forward demodulation 21746,4510
  have eq22548 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X5 ◇ X5) ◇ ((((X6 ◇ X6) ◇ X7) ◇ (X5 ◇ X5)) ◇ (((X0 ◇ X1) ◇ X1) ◇ (((((X2 ◇ X3) ◇ X3) ◇ (((X4 ◇ X4) ◇ (X3 ◇ X2)) ◇ X3)) ◇ (X1 ◇ X0)) ◇ X1)))) = X7 := superpose eq51 eq118 -- superposition 118,51
  have eq22836 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X0 ◇ X1) ◇ X1) ◇ (((((X2 ◇ X3) ◇ X3) ◇ (((X4 ◇ X4) ◇ (X3 ◇ X2)) ◇ X3)) ◇ (X1 ◇ X0)) ◇ X1)) ◇ (((X6 ◇ X6) ◇ X7) ◇ (X5 ◇ X5))) = X7 := superpose eq21777 eq22548 -- forward demodulation 22548,21777
  have eq23426 (X0 X1 X2 X3 X5 X6 X7 : G) : ((((X0 ◇ X1) ◇ X1) ◇ (((((X2 ◇ X3) ◇ X3) ◇ ((X2 ◇ X3) ◇ X3)) ◇ (X1 ◇ X0)) ◇ X1)) ◇ (((X6 ◇ X6) ◇ X7) ◇ (X5 ◇ X5))) = X7 := superpose eq21225 eq22836 -- forward demodulation 22836,21225
  have eq23743 (X0 X1 X5 X6 X7 : G) : ((((X0 ◇ X1) ◇ X1) ◇ ((X0 ◇ X1) ◇ X1)) ◇ (((X6 ◇ X6) ◇ X7) ◇ (X5 ◇ X5))) = X7 := superpose eq21225 eq23426 -- forward demodulation 23426,21225
  have eq23897 (X5 X6 X7 : G) : ((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ X7)) = X7 := superpose eq21777 eq23743 -- forward demodulation 23743,21777
  have eq23985 (X6 X7 : G) : (X7 ◇ (X6 ◇ X6)) = X7 := superpose eq21777 eq23897 -- forward demodulation 23897,21777
  have eq27645 (X0 X1 X2 X3 : G) : ((X0 ◇ (X1 ◇ X1)) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X1 ◇ X1))) = X3 := superpose eq23985 eq9 -- superposition 9,23985
  have eq27712 (X0 X1 X2 X3 : G) : ((X0 ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X1 ◇ X1) ◇ X0))) = X3 := superpose eq23985 eq27645 -- forward demodulation 27645,23985
  have eq27916 (X0 X1 X2 X3 : G) : (X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X1 ◇ X1) ◇ X0))) = X3 := superpose eq23985 eq27712 -- forward demodulation 27712,23985
  have eq30259 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ ((((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X1 ◇ X1))) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)))) ◇ X0) = X6 := superpose eq61 eq24 -- superposition 24,61
  have eq30343 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((((((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ X4) ◇ X4) ◇ (((X5 ◇ X5) ◇ X0) ◇ X4)) ◇ sK0) ◇ sK2) ◇ (((((((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ X4) ◇ X4) ◇ (((X5 ◇ X5) ◇ X0) ◇ X4)) ◇ sK1) ◇ sK2))) := superpose eq61 eq95 -- superposition 95,61
  have eq30370 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((((((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ X2))) ◇ X4) ◇ X4) ◇ (((X5 ◇ X5) ◇ X0) ◇ X4)) ◇ sK0) ◇ sK2) ◇ (((((((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ X2))) ◇ X4) ◇ X4) ◇ (((X5 ◇ X5) ◇ X0) ◇ X4)) ◇ sK1) ◇ sK2))) := superpose eq23985 eq30343 -- forward demodulation 30343,23985
  have eq30454 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X1 ◇ X1))) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) ◇ X0) = X6 := superpose eq21777 eq30259 -- forward demodulation 30259,21777
  have eq30747 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((((((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4) ◇ X4) ◇ (((X5 ◇ X5) ◇ X0) ◇ X4)) ◇ sK0) ◇ sK2) ◇ (((((((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4) ◇ X4) ◇ (((X5 ◇ X5) ◇ X0) ◇ X4)) ◇ sK1) ◇ sK2))) := superpose eq23985 eq30370 -- forward demodulation 30370,23985
  have eq30821 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X1 ◇ X1))) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X6 := superpose eq23985 eq30454 -- forward demodulation 30454,23985
  have eq31060 (X0 X1 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((((((X1 ◇ X1) ◇ X0) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4) ◇ X4) ◇ (((X5 ◇ X5) ◇ X0) ◇ X4)) ◇ sK0) ◇ sK2) ◇ ((((((((X1 ◇ X1) ◇ X0) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4) ◇ X4) ◇ (((X5 ◇ X5) ◇ X0) ◇ X4)) ◇ sK1) ◇ sK2))) := superpose eq23985 eq30747 -- forward demodulation 30747,23985
  have eq31127 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X1 ◇ X1))) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X6 := superpose eq23985 eq30821 -- forward demodulation 30821,23985
  have eq31397 (X0 X2 X6 : G) : ((X6 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X6 := superpose eq4463 eq31127 -- forward demodulation 31127,4463
  have eq33640 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X4)))) ◇ (X5 ◇ X5)) ◇ (X5 ◇ X5)) = (((X4 ◇ X3) ◇ X3) ◇ (X0 ◇ X3)) := superpose eq31397 eq89 -- superposition 89,31397
  have eq33641 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X4)))) ◇ (X5 ◇ X5)) = (((X4 ◇ X3) ◇ X3) ◇ (X0 ◇ X3)) := superpose eq23985 eq33640 -- forward demodulation 33640,23985
  have eq33853 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X4)))) = (((X4 ◇ X3) ◇ X3) ◇ (X0 ◇ X3)) := superpose eq23985 eq33641 -- forward demodulation 33641,23985
  have eq33971 (X0 X2 X3 X4 : G) : (((X4 ◇ X3) ◇ X3) ◇ (X0 ◇ X3)) = (((X2 ◇ X2) ◇ (X3 ◇ X4)) ◇ X0) := superpose eq21777 eq33853 -- forward demodulation 33853,21777
  have eq34016 (X0 X3 X4 : G) : (((X4 ◇ X3) ◇ X3) ◇ (X0 ◇ X3)) = ((X4 ◇ X3) ◇ X0) := superpose eq21777 eq33971 -- forward demodulation 33971,21777
  have eq52448 (X0 X2 X3 : G) : (X0 ◇ X3) = ((X0 ◇ X2) ◇ (X3 ◇ X2)) := superpose eq31397 eq34016 -- superposition 34016,31397
  have eq52713 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq34016 eq31060 -- superposition 31060,34016
  have eq53048 (X0 X1 X4 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ X1) ◇ ((X4 ◇ X4) ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X4 ◇ X4) ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq31397 eq52713 -- forward demodulation 52713,31397
  have eq53289 (X0 X1 X4 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X4 ◇ X4) ◇ X1)) ◇ sK0) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X4 ◇ X4) ◇ X1)) ◇ sK1))) := superpose eq52448 eq53048 -- forward demodulation 53048,52448
  have eq53449 (X4 : G) : sK0 ≠ (sK1 ◇ (((X4 ◇ X4) ◇ sK0) ◇ ((X4 ◇ X4) ◇ sK1))) := superpose eq139 eq53289 -- forward demodulation 53289,139
  subsumption eq53449 eq27916

set_option maxHeartbeats 1500000 in
theorem Equation163875310_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation163875310 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X2) ◇ X0)) ◇ (X3 ◇ X2)) ◇ X2) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ (((X3 ◇ X3) ◇ (((X2 ◇ X4) ◇ X2) ◇ X0)) ◇ (X4 ◇ X2))) ◇ X2) ◇ X5)) ◇ X0) ◇ X2) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq59 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((((X0 ◇ X1) ◇ X3) ◇ (X0 ◇ X1)) ◇ (((X1 ◇ X0) ◇ X1) ◇ X4))) ◇ (X3 ◇ (X0 ◇ X1)))) ◇ (X0 ◇ X1)) ◇ X1) = X4 := superpose eq10 eq6 -- superposition 6,10
    have eq542 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (((X3 ◇ X2) ◇ X3) ◇ X0)) ◇ (X2 ◇ X3)) = X3 := superpose eq59 eq10 -- superposition 10,59
    have eq627 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq542 eq6 -- superposition 6,542
    have eq873 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq627 eq7 -- superposition 7,627
    subsumption eq873 eq627
  have h11 : Equation11 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X2) ◇ X0)) ◇ (X3 ◇ X2)) ◇ X2) = X0 := mod_symm (h ..)
    have eq7 : sK0 ≠ (sK0 ◇ (sK1 ◇ sK1)) := mod_symm nh
    have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ (((X3 ◇ X3) ◇ (((X2 ◇ X4) ◇ X2) ◇ X0)) ◇ (X4 ◇ X2))) ◇ X2) ◇ X5)) ◇ X0) ◇ X2) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq59 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((((X0 ◇ X1) ◇ X3) ◇ (X0 ◇ X1)) ◇ (((X1 ◇ X0) ◇ X1) ◇ X4))) ◇ (X3 ◇ (X0 ◇ X1)))) ◇ (X0 ◇ X1)) ◇ X1) = X4 := superpose eq10 eq6 -- superposition 6,10
    have eq542 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (((X3 ◇ X2) ◇ X3) ◇ X0)) ◇ (X2 ◇ X3)) = X3 := superpose eq59 eq10 -- superposition 10,59
    have eq627 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq542 eq6 -- superposition 6,542
    have eq931 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ X1) = (((X0 ◇ X0) ◇ (X2 ◇ X1)) ◇ X1) := superpose eq627 eq6 -- superposition 6,627
    have eq966 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq627 eq7 -- superposition 7,627
    have eq1351 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = ((X1 ◇ X1) ◇ X1) := superpose eq627 eq931 -- superposition 931,627
    have eq1419 (X0 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ X0)) = X0 := superpose eq931 eq542 -- superposition 542,931
    have eq5471 (X0 X1 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X1 ◇ X1)) = X1 := superpose eq1351 eq1419 -- superposition 1419,1351
    have eq5908 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X1)) ◇ (X0 ◇ X0)) = X1 := superpose eq627 eq5471 -- superposition 5471,627
    have eq7354 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq5908 eq542 -- superposition 542,5908
    have eq7660 : sK0 ≠ sK0 := superpose eq7354 eq966 -- superposition 966,7354
    subsumption eq7660 rfl
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq8 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X2) ◇ X0)) ◇ (X3 ◇ X2)) ◇ X2) = X0 := mod_symm (h ..)
  have eq9 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq10 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := mod_symm (h11 ..)
  have eq11 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq17 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq9 eq11 -- superposition 11,9
  have eq36 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ X0) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X0) ◇ (X2 ◇ X2))) ◇ (X2 ◇ X2)) = X2 := superpose eq8 eq8 -- superposition 8,8
  have eq42 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ X1) = (((X0 ◇ X0) ◇ (X2 ◇ X1)) ◇ X1) := superpose eq9 eq8 -- superposition 8,9
  have eq44 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) ◇ X2) = X3 := superpose eq9 eq8 -- superposition 8,9
  have eq48 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ X1) = X2 := superpose eq10 eq8 -- superposition 8,10
  have eq54 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3)) ◇ X2) = X3 := superpose eq10 eq44 -- forward demodulation 44,10
  have eq58 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X0) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X0) ◇ (X2 ◇ X2))) = X2 := superpose eq10 eq36 -- forward demodulation 36,10
  have eq65 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X2) ◇ X2) ◇ X0)) = X2 := superpose eq10 eq58 -- forward demodulation 58,10
  have eq78 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = ((X0 ◇ X0) ◇ X1) := superpose eq9 eq42 -- superposition 42,9
  have eq120 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq78 eq17 -- superposition 17,78
  have eq152 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq9 eq120 -- superposition 120,9
  have eq387 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ X0)) = X0 := superpose eq48 eq10 -- superposition 10,48
  have eq391 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0)) = X0 := superpose eq10 eq387 -- forward demodulation 387,10
  have eq402 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq10 eq391 -- forward demodulation 391,10
  have eq497 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X4)) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) = X4 := superpose eq402 eq8 -- superposition 8,402
  have eq500 (X0 X1 X2 X4 : G) : ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X4)) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) = X4 := superpose eq10 eq497 -- forward demodulation 497,10
  have eq511 (X0 X2 X4 : G) : ((X4 ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) = X4 := superpose eq402 eq500 -- forward demodulation 500,402
  have eq555 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X1 ◇ X0)) = (((X0 ◇ X1) ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)) := superpose eq42 eq511 -- superposition 511,42
  have eq578 (X0 X1 X2 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X1 := superpose eq511 eq511 -- superposition 511,511
  have eq631 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X2 ◇ X2) ◇ (X1 ◇ X0)) := superpose eq511 eq555 -- forward demodulation 555,511
  have eq1024 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) = X3 := superpose eq54 eq48 -- superposition 48,54
  have eq1142 (X0 X1 X2 : G) : (X1 ◇ X0) = (((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ X1) ◇ X0)) := superpose eq42 eq65 -- superposition 65,42
  have eq1598 (X0 X1 X2 X3 : G) : (X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X1 ◇ X1) ◇ X0))) = X3 := superpose eq511 eq1024 -- superposition 1024,511
  have eq1932 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ (((X0 ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4)) ◇ (((X1 ◇ X0) ◇ X1) ◇ ((X3 ◇ X3) ◇ X1))) ◇ ((X3 ◇ X3) ◇ X1)) = X4 := superpose eq1142 eq8 -- superposition 8,1142
  have eq1951 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ (((X0 ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4)) ◇ (X1 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X1)) = X4 := superpose eq511 eq1932 -- forward demodulation 1932,511
  have eq2014 (X0 X1 X3 X4 : G) : (((X4 ◇ ((X0 ◇ X1) ◇ ((X3 ◇ X3) ◇ X1))) ◇ (X1 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X1)) = X4 := superpose eq631 eq1951 -- forward demodulation 1951,631
  have eq2033 (X0 X1 X3 X4 : G) : (((X4 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X1)) = X4 := superpose eq511 eq2014 -- forward demodulation 2014,511
  have eq3219 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq2033 eq578 -- superposition 578,2033
  have eq3464 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq3219 eq152 -- superposition 152,3219
  have eq3545 : sK0 ≠ sK0 := superpose eq1598 eq3464 -- forward demodulation 3464,1598
  subsumption eq3545 rfl

end HNAllLaws

#print axioms HNAllLaws.Equation90263396_implies_Equation42323216
#print axioms HNAllLaws.Equation163875310_implies_Equation42323216
