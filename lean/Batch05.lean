import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation42323216_implies_Equation68189996 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation68189996 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation68190031_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation68190031 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (X3 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X3)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ (X3 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ ((X5 ◇ X0) ◇ ((X7 ◇ X7) ◇ (X6 ◇ X6))))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : (X5 ◇ X5) = ((X1 ◇ X1) ◇ (((X0 ◇ (X2 ◇ X3)) ◇ ((X4 ◇ X4) ◇ X2)) ◇ (X0 ◇ ((X6 ◇ X6) ◇ X3)))) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X5 ◇ X5) ◇ X3)) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ (X0 ◇ (X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3))))) = X1 := superpose eq6 eq6 -- superposition 6,6
  have eq17 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq12 eq12 -- superposition 12,12
  have eq19 (X0 X1 X2 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) = X0 := superpose eq12 eq6 -- superposition 6,12
  have eq24 (X2 X3 : G) : (X3 ◇ X3) = (X2 ◇ X2) := superpose eq19 eq17 -- forward demodulation 17,19
  have eq40 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ (X6 ◇ (X3 ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))))) = (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X3)) ◇ X6) := superpose eq11 eq11 -- superposition 11,11
  have eq41 (X0 X1 X2 X6 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X2)) = ((X6 ◇ X6) ◇ (X1 ◇ X2)) := superpose eq11 eq11 -- superposition 11,11
  have eq64 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) ◇ (X4 ◇ (X5 ◇ X5))) ◇ ((X6 ◇ X6) ◇ X4)) ◇ X2) = X0 := superpose eq11 eq6 -- superposition 6,11
  have eq80 (X0 X1 X2 X3 X6 X7 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X3)) ◇ X6) = ((X7 ◇ X7) ◇ (X6 ◇ X3)) := superpose eq19 eq40 -- forward demodulation 40,19
  have eq115 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ (X4 ◇ X4))))) = X3 := superpose eq24 eq12 -- superposition 12,24
  have eq117 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq24 eq7 -- superposition 7,24
  have eq128 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ X3)))) := superpose eq24 eq6 -- superposition 6,24
  have eq133 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) = X3 := superpose eq19 eq115 -- forward demodulation 115,19
  have eq159 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ ((X9 ◇ X9) ◇ ((X4 ◇ (X5 ◇ X6)) ◇ ((X7 ◇ X7) ◇ X5)))) ◇ ((X3 ◇ X3) ◇ ((X10 ◇ X10) ◇ (X4 ◇ ((X8 ◇ X8) ◇ X6)))))) := superpose eq9 eq9 -- superposition 9,9
  have eq249 (X0 X1 X4 X5 X6 X7 X8 X9 : G) : (X1 ◇ X1) = ((X4 ◇ ((X8 ◇ X8) ◇ X6)) ◇ ((X0 ◇ X0) ◇ ((X9 ◇ X9) ◇ ((X4 ◇ (X5 ◇ X6)) ◇ ((X7 ◇ X7) ◇ X5))))) := superpose eq128 eq159 -- forward demodulation 159,128
  have eq258 (X1 X4 X5 X6 X7 X8 : G) : (X1 ◇ X1) = ((X4 ◇ ((X8 ◇ X8) ◇ X6)) ◇ ((X4 ◇ (X5 ◇ X6)) ◇ ((X7 ◇ X7) ◇ X5))) := superpose eq133 eq249 -- forward demodulation 249,133
  have eq262 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X0) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq11 eq117 -- superposition 117,11
  have eq408 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ (sK1 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))))) ◇ sK2))) := superpose eq11 eq262 -- superposition 262,11
  have eq409 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ (sK1 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2)))) ◇ sK2))) := superpose eq19 eq408 -- forward demodulation 408,19
  have eq424 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq19 eq409 -- forward demodulation 409,19
  have eq428 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq19 eq424 -- forward demodulation 424,19
  have eq430 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq19 eq428 -- forward demodulation 428,19
  have eq477 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X3 ◇ (X2 ◇ X2)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))))) = X3 := superpose eq8 eq8 -- superposition 8,8
  have eq512 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X8 ◇ X8) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ (X2 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5))))) ◇ ((X6 ◇ X6) ◇ (X7 ◇ X7))) ◇ X3))) = X1 := superpose eq11 eq8 -- superposition 8,11
  have eq559 (X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ (X2 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5))))) ◇ ((X6 ◇ X6) ◇ (X7 ◇ X7))) ◇ X3) = X1 := superpose eq133 eq512 -- forward demodulation 512,133
  have eq579 (X2 X3 X4 X5 : G) : ((X3 ◇ (X2 ◇ X2)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) = X3 := superpose eq133 eq477 -- forward demodulation 477,133
  have eq627 (X1 X2 X3 X4 X5 : G) : ((X1 ◇ (X2 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5))))) ◇ X3) = X1 := superpose eq19 eq559 -- forward demodulation 559,19
  have eq631 (X2 X3 : G) : (X3 ◇ (X2 ◇ X2)) = X3 := superpose eq19 eq579 -- forward demodulation 579,19
  have eq669 (X0 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq24 eq430 -- superposition 430,24
  have eq734 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ (X3 ◇ X0)) = ((X0 ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1))) ◇ X3) := superpose eq631 eq11 -- superposition 11,631
  have eq771 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X0) ◇ ((X4 ◇ X4) ◇ X0)))) = X3 := superpose eq631 eq6 -- superposition 6,631
  have eq772 (X0 X3 X4 : G) : ((X3 ◇ X0) ◇ ((X4 ◇ X4) ◇ X0)) = X3 := superpose eq133 eq771 -- forward demodulation 771,133
  have eq777 (X0 X3 X4 : G) : (X0 ◇ X3) = ((X4 ◇ X4) ◇ (X3 ◇ X0)) := superpose eq19 eq734 -- forward demodulation 734,19
  have eq8216 (X0 X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ (X1 ◇ X2)) = (X0 ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X4 ◇ X4)))) := superpose eq627 eq41 -- superposition 41,627
  have eq8235 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (sK0 ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2)))) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq627 eq669 -- superposition 669,627
  have eq8311 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (sK0 ◇ ((X1 ◇ X1) ◇ X0))) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq631 eq8235 -- forward demodulation 8235,631
  have eq8330 (X0 X1 X2 X3 X5 : G) : ((X5 ◇ X5) ◇ (X1 ◇ X2)) = (X0 ◇ ((X1 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq631 eq8216 -- forward demodulation 8216,631
  have eq8562 (X0 X1 X2 X3 : G) : (X2 ◇ X1) = (X0 ◇ ((X1 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq777 eq8330 -- forward demodulation 8330,777
  have eq9655 (X0 X1 X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X1) ◇ (X3 ◇ X3)))) ◇ (sK0 ◇ X0)) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq12 eq8311 -- superposition 8311,12
  have eq9750 (X0 X1 X2 X5 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X1))) ◇ (sK0 ◇ X0)) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq631 eq9655 -- forward demodulation 9655,631
  have eq24401 (X0 X1 X2 X3 X4 X5 X7 : G) : sK0 ≠ (sK1 ◇ (((((X4 ◇ X0) ◇ (X5 ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4))) ◇ (sK0 ◇ X5)) ◇ sK2) ◇ (((X7 ◇ X7) ◇ sK1) ◇ sK2))) := superpose eq11 eq9750 -- superposition 9750,11
  have eq24664 (X0 X1 X3 X4 X5 X7 : G) : sK0 ≠ (sK1 ◇ (((((X4 ◇ X0) ◇ (X5 ◇ (((X0 ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4))) ◇ (sK0 ◇ X5)) ◇ sK2) ◇ (((X7 ◇ X7) ◇ sK1) ◇ sK2))) := superpose eq631 eq24401 -- forward demodulation 24401,631
  have eq24767 (X0 X4 X5 X7 : G) : sK0 ≠ (sK1 ◇ (((((X4 ◇ X0) ◇ (X5 ◇ (X0 ◇ X4))) ◇ (sK0 ◇ X5)) ◇ sK2) ◇ (((X7 ◇ X7) ◇ sK1) ◇ sK2))) := superpose eq772 eq24664 -- forward demodulation 24664,772
  have eq28959 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X1) ◇ ((sK2 ◇ (((X2 ◇ X2) ◇ sK0) ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0))) ◇ (((X4 ◇ X4) ◇ sK1) ◇ sK2))) := superpose eq627 eq24767 -- superposition 24767,627
  have eq29006 (X0 X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X1) ◇ ((sK2 ◇ ((X2 ◇ X2) ◇ sK0)) ◇ (X1 ◇ X0))) ◇ (((X4 ◇ X4) ◇ sK1) ◇ sK2))) := superpose eq631 eq28959 -- forward demodulation 28959,631
  have eq34361 (X0 X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ X2) ◇ (sK2 ◇ (X2 ◇ sK0))) ◇ (X0 ◇ X0)) ◇ (((X4 ◇ X4) ◇ sK1) ◇ sK2))) := superpose eq258 eq29006 -- superposition 29006,258
  have eq34440 (X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ X2) ◇ (sK2 ◇ (X2 ◇ sK0))) ◇ (((X4 ◇ X4) ◇ sK1) ◇ sK2))) := superpose eq631 eq34361 -- forward demodulation 34361,631
  have eq34621 (X0 X1 X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ ((sK2 ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X3) ◇ sK0)) ◇ X3)) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq80 eq34440 -- superposition 34440,80
  have eq34676 (X1 X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ ((X3 ◇ (sK2 ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X3) ◇ sK0))) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq777 eq34621 -- forward demodulation 34621,777
  have eq34746 (X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ ((X3 ◇ (sK2 ◇ (((X2 ◇ X2) ◇ X3) ◇ sK0))) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq777 eq34676 -- forward demodulation 34676,777
  have eq34862 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ X2) ◇ sK0))) ◇ (sK2 ◇ X0)) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq64 eq34746 -- superposition 34746,64
  have eq34939 (X0 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X2 ◇ X2) ◇ sK0) ◇ X0) ◇ (sK2 ◇ X0)) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq777 eq34862 -- forward demodulation 34862,777
  have eq35485 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((((X1 ◇ X1) ◇ sK1) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK2) ◇ (X3 ◇ X3))))) := superpose eq627 eq34939 -- superposition 34939,627
  have eq35486 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((((X1 ◇ X1) ◇ sK1) ◇ sK2) ◇ ((X2 ◇ X2) ◇ sK2)))) := superpose eq631 eq35485 -- forward demodulation 35485,631
  have eq35550 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq772 eq35486 -- forward demodulation 35486,772
  have eq35581 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq8562 eq35550 -- forward demodulation 35550,8562
  subsumption eq35581 eq631

theorem Equation42323216_implies_Equation68190031 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation68190031 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation68653446 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation68653446 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation68653573 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation68653573 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation68653719 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation68653719 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation68653865_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation68653865 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ ((X3 ◇ X2) ◇ X2)) ◇ (X2 ◇ X3)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq11 (X0 X1 X2 X3 : G) : ((((X0 ◇ ((X3 ◇ X2) ◇ X2)) ◇ (X2 ◇ X3)) ◇ X2) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq25 (X0 X1 X2 X4 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X2)) = ((X4 ◇ X4) ◇ (X1 ◇ X2)) := superpose eq11 eq11 -- superposition 11,11
  have eq49 (X0 X1 X5 : G) : ((X1 ◇ X1) ◇ X0) = ((X5 ◇ X5) ◇ X0) := superpose eq6 eq25 -- superposition 25,6
  have eq81 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = ((X3 ◇ X3) ◇ (X2 ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X2)) ◇ (X2 ◇ X1)))) := superpose eq25 eq6 -- superposition 6,25
  have eq90 (X0 X4 : G) : (X0 ◇ X0) = (X4 ◇ X4) := superpose eq6 eq81 -- forward demodulation 81,6
  have eq124 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X0 ◇ X0)))) = X3 := superpose eq90 eq6 -- superposition 6,90
  have eq128 (X0 X1 X2 : G) : (X0 ◇ X0) = ((X2 ◇ X2) ◇ (X1 ◇ X1)) := superpose eq90 eq25 -- superposition 25,90
  have eq223 (X0 X1 X2 X4 : G) : (X2 ◇ X2) = (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X4 ◇ X4)) := superpose eq128 eq128 -- superposition 128,128
  have eq264 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) := superpose eq128 eq6 -- superposition 6,128
  have eq1010 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X2))) := superpose eq264 eq49 -- superposition 49,264
  have eq1817 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X0)) ◇ ((X4 ◇ X4) ◇ (X4 ◇ X4))))) = X3 := superpose eq223 eq124 -- superposition 124,223
  have eq1890 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) = X1 := superpose eq1010 eq124 -- superposition 124,1010
  have eq1944 (X0 X3 : G) : (X3 ◇ (X0 ◇ X0)) = X3 := superpose eq1890 eq1817 -- forward demodulation 1817,1890
  have eq1992 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ (X2 ◇ X2)))) = X0 := superpose eq1944 eq124 -- superposition 124,1944
  have eq2071 (X0 X1 X2 X3 : G) : (((X0 ◇ ((X1 ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ ((X2 ◇ X2) ◇ X1)) ◇ (X2 ◇ X2)) = ((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X0)) := superpose eq1944 eq11 -- superposition 11,1944
  have eq2073 (X0 X1 X2 X3 : G) : ((X0 ◇ ((X1 ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ ((X2 ◇ X2) ◇ X1)) = ((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X0)) := superpose eq1944 eq2071 -- forward demodulation 2071,1944
  have eq2079 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq1944 eq1992 -- forward demodulation 1992,1944
  have eq2097 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X0)) = ((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ ((X2 ◇ X2) ◇ X1)) := superpose eq1944 eq2073 -- forward demodulation 2073,1944
  have eq2109 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X0)) = ((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) := superpose eq1944 eq2097 -- forward demodulation 2097,1944
  have eq2114 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) = X0 := superpose eq2079 eq2109 -- forward demodulation 2109,2079
  have eq2167 (X0 X1 X3 X4 : G) : ((X1 ◇ X1) ◇ X0) = (X3 ◇ ((X0 ◇ ((X4 ◇ X4) ◇ X3)) ◇ (X4 ◇ X4))) := superpose eq124 eq2079 -- superposition 2079,124
  have eq2302 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ ((((X4 ◇ X4) ◇ X0) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ X0))) = X3 := superpose eq2079 eq6 -- superposition 6,2079
  have eq2313 (X0 X2 X3 X4 : G) : ((X3 ◇ ((((X4 ◇ X4) ◇ X0) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ X0) = X3 := superpose eq2079 eq2302 -- forward demodulation 2302,2079
  have eq2347 (X0 X1 X3 X4 : G) : ((X1 ◇ X1) ◇ X0) = (X3 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X3))) := superpose eq1944 eq2167 -- forward demodulation 2167,1944
  have eq2383 (X0 X2 X3 X4 : G) : ((X3 ◇ (((X4 ◇ X4) ◇ X0) ◇ (X2 ◇ X2))) ◇ X0) = X3 := superpose eq1944 eq2313 -- forward demodulation 2313,1944
  have eq2406 (X0 X3 X4 : G) : ((X3 ◇ ((X4 ◇ X4) ◇ X0)) ◇ X0) = X3 := superpose eq1944 eq2383 -- forward demodulation 2383,1944
  have eq2554 (X0 X1 X2 X3 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X3)))) := superpose eq2114 eq124 -- superposition 124,2114
  have eq2610 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq1944 eq2554 -- forward demodulation 2554,1944
  have eq2737 (X0 X1 X3 X4 : G) : ((X1 ◇ X0) ◇ (X3 ◇ ((X0 ◇ ((X4 ◇ X4) ◇ X3)) ◇ (X4 ◇ X4)))) = X1 := superpose eq124 eq2406 -- superposition 2406,124
  have eq2858 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X2) ◇ X2))) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X2 ◇ X4)))) := superpose eq2406 eq6 -- superposition 6,2406
  have eq2865 (X0 X2 X3 X4 : G) : (X0 ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X2) ◇ X2))) = ((X0 ◇ (X2 ◇ X4)) ◇ X2) := superpose eq2610 eq2858 -- forward demodulation 2858,2610
  have eq2907 (X0 X1 X3 X4 : G) : ((X1 ◇ X0) ◇ (X3 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X3)))) = X1 := superpose eq1944 eq2737 -- forward demodulation 2737,1944
  have eq2926 (X0 X2 X4 : G) : ((X0 ◇ (X2 ◇ X4)) ◇ X2) = (X0 ◇ (X2 ◇ (X4 ◇ X2))) := superpose eq2610 eq2865 -- forward demodulation 2865,2610
  have eq4850 (X0 X1 X2 X3 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X3) ◇ X0))) = X2 := superpose eq2347 eq2114 -- superposition 2114,2347
  have eq8075 (X0 X1 X2 X3 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ ((X3 ◇ X3) ◇ X2)) ◇ X2))) := superpose eq2907 eq2926 -- superposition 2926,2907
  have eq8272 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq2406 eq8075 -- forward demodulation 8075,2406
  have eq8604 : sK0 ≠ (sK1 ◇ (((sK1 ◇ sK1) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq8272 eq7 -- superposition 7,8272
  subsumption eq8604 eq4850

theorem Equation42323216_implies_Equation68653865 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation68653865 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation68654183_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation68654183 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ ((X3 ◇ X4) ◇ X2)) ◇ (X4 ◇ X3)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ (X0 ◇ X2)) ◇ ((X5 ◇ ((X0 ◇ ((X6 ◇ X7) ◇ X5)) ◇ (X7 ◇ X6))) ◇ (X4 ◇ X4))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ ((X3 ◇ X4) ◇ X2)) ◇ (X4 ◇ X3))) ◇ ((X5 ◇ X0) ◇ (X6 ◇ X6)))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 : G) : (X6 ◇ X6) = ((X1 ◇ X1) ◇ (((X0 ◇ ((X2 ◇ X3) ◇ (X4 ◇ X5))) ◇ (X3 ◇ X2)) ◇ (X0 ◇ (X5 ◇ X4)))) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ (((X4 ◇ ((X0 ◇ ((X5 ◇ X6) ◇ X4)) ◇ (X6 ◇ X5))) ◇ (X7 ◇ X7)) ◇ X2)) ◇ X0))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ ((X3 ◇ X4) ◇ X5)) ◇ (X4 ◇ X3)) ◇ X5) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq91 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq9 eq6 -- superposition 6,9
  have eq113 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq91 eq91 -- superposition 91,91
  have eq342 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq113 eq7 -- superposition 7,113
  have eq393 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : (((X3 ◇ ((X5 ◇ X6) ◇ X7)) ◇ (X6 ◇ X5)) ◇ X7) = ((X4 ◇ X4) ◇ (X2 ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ ((X8 ◇ ((X1 ◇ ((X9 ◇ X10) ◇ X8)) ◇ (X10 ◇ X9))) ◇ (X11 ◇ X11))))) := superpose eq12 eq8 -- superposition 8,12
  have eq459 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X2 ◇ X2) ◇ (X3 ◇ ((X4 ◇ (X5 ◇ X3)) ◇ ((X6 ◇ ((X5 ◇ ((X7 ◇ X8) ◇ X6)) ◇ (X8 ◇ X7))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1)))))) = X4 := superpose eq91 eq8 -- superposition 8,91
  have eq460 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq9 eq8 -- superposition 8,9
  have eq504 (X0 X1 X3 X4 X5 X6 X7 X8 : G) : (((X4 ◇ (X5 ◇ X3)) ◇ ((X6 ◇ ((X5 ◇ ((X7 ◇ X8) ◇ X6)) ◇ (X8 ◇ X7))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1)))) ◇ X3) = X4 := superpose eq460 eq459 -- forward demodulation 459,460
  have eq558 (X0 X1 X2 X3 X5 X6 X7 X8 X9 X10 X11 : G) : (((X3 ◇ ((X5 ◇ X6) ◇ X7)) ◇ (X6 ◇ X5)) ◇ X7) = ((((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ ((X8 ◇ ((X1 ◇ ((X9 ◇ X10) ◇ X8)) ◇ (X10 ◇ X9))) ◇ (X11 ◇ X11))) ◇ X2) := superpose eq460 eq393 -- forward demodulation 393,460
  have eq578 (X1 X3 X4 X5 X6 X7 X8 : G) : (((X4 ◇ (X5 ◇ X3)) ◇ ((X6 ◇ ((X5 ◇ ((X7 ◇ X8) ◇ X6)) ◇ (X8 ◇ X7))) ◇ (X1 ◇ X1))) ◇ X3) = X4 := superpose eq460 eq504 -- forward demodulation 504,460
  have eq603 (X1 X2 X3 X5 X6 X7 X8 X9 X10 X11 : G) : (((X3 ◇ ((X5 ◇ X6) ◇ X7)) ◇ (X6 ◇ X5)) ◇ X7) = (((X3 ◇ (X1 ◇ X2)) ◇ ((X8 ◇ ((X1 ◇ ((X9 ◇ X10) ◇ X8)) ◇ (X10 ◇ X9))) ◇ (X11 ◇ X11))) ◇ X2) := superpose eq460 eq558 -- forward demodulation 558,460
  have eq619 (X3 X5 X6 X7 : G) : (((X3 ◇ ((X5 ◇ X6) ◇ X7)) ◇ (X6 ◇ X5)) ◇ X7) = X3 := superpose eq578 eq603 -- forward demodulation 603,578
  have eq625 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (((X1 ◇ ((X2 ◇ X3) ◇ (X4 ◇ X5))) ◇ (X3 ◇ X2)) ◇ (X1 ◇ (X5 ◇ X4)))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ ((X2 ◇ X3) ◇ (X4 ◇ X5))) ◇ (X3 ◇ X2)) ◇ (X1 ◇ (X5 ◇ X4)))) ◇ sK1) ◇ sK2))) := superpose eq10 eq342 -- superposition 342,10
  have eq628 (X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ (X5 ◇ X4)) ◇ ((X1 ◇ ((X2 ◇ X3) ◇ (X4 ◇ X5))) ◇ (X3 ◇ X2))) ◇ sK0) ◇ sK2) ◇ ((((X1 ◇ (X5 ◇ X4)) ◇ ((X1 ◇ ((X2 ◇ X3) ◇ (X4 ◇ X5))) ◇ (X3 ◇ X2))) ◇ sK1) ◇ sK2))) := superpose eq460 eq625 -- forward demodulation 625,460
  have eq731 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((X11 ◇ X11) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ (((X2 ◇ ((X3 ◇ ((X4 ◇ X5) ◇ X2)) ◇ (X5 ◇ X4))) ◇ (X6 ◇ X6)) ◇ (((X7 ◇ ((X8 ◇ X9) ◇ X10)) ◇ (X9 ◇ X8)) ◇ X10))) ◇ X3) ◇ X7))) = X1 := superpose eq12 eq11 -- superposition 11,12
  have eq739 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ ((X9 ◇ ((((X0 ◇ (((X3 ◇ ((X4 ◇ ((X5 ◇ X6) ◇ X3)) ◇ (X6 ◇ X5))) ◇ (X7 ◇ X7)) ◇ X8)) ◇ X4) ◇ X8) ◇ X2)) ◇ (X10 ◇ X10)))) = X9 := superpose eq11 eq9 -- superposition 9,11
  have eq742 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ (X0 ◇ (((((X0 ◇ (((X3 ◇ ((X4 ◇ ((X5 ◇ X6) ◇ X3)) ◇ (X6 ◇ X5))) ◇ (X7 ◇ X7)) ◇ X8)) ◇ X4) ◇ X8) ◇ (X9 ◇ X10)) ◇ (X10 ◇ X9)))) := superpose eq11 eq10 -- superposition 10,11
  have eq743 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((((X0 ◇ (((X1 ◇ ((X2 ◇ ((X3 ◇ X4) ◇ X1)) ◇ (X4 ◇ X3))) ◇ (X5 ◇ X5)) ◇ X6)) ◇ X2) ◇ ((X7 ◇ X8) ◇ X9)) ◇ (X8 ◇ X7)) ◇ X9) ◇ X6) = X0 := superpose eq11 eq12 -- superposition 12,11
  have eq789 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X0 ◇ (((X1 ◇ ((X2 ◇ ((X3 ◇ X4) ◇ X1)) ◇ (X4 ◇ X3))) ◇ (X5 ◇ X5)) ◇ X6)) ◇ X2) ◇ X6) = X0 := superpose eq619 eq743 -- forward demodulation 743,619
  have eq790 (X0 X1 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X1 ◇ X1) = ((((((X0 ◇ (((X3 ◇ ((X4 ◇ ((X5 ◇ X6) ◇ X3)) ◇ (X6 ◇ X5))) ◇ (X7 ◇ X7)) ◇ X8)) ◇ X4) ◇ X8) ◇ (X9 ◇ X10)) ◇ (X10 ◇ X9)) ◇ X0) := superpose eq460 eq742 -- forward demodulation 742,460
  have eq792 (X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (((X9 ◇ ((((X0 ◇ (((X3 ◇ ((X4 ◇ ((X5 ◇ X6) ◇ X3)) ◇ (X6 ◇ X5))) ◇ (X7 ◇ X7)) ◇ X8)) ◇ X4) ◇ X8) ◇ X2)) ◇ (X10 ◇ X10)) ◇ (X2 ◇ X0)) = X9 := superpose eq460 eq739 -- forward demodulation 739,460
  have eq799 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((((X1 ◇ (((X2 ◇ ((X3 ◇ ((X4 ◇ X5) ◇ X2)) ◇ (X5 ◇ X4))) ◇ (X6 ◇ X6)) ◇ (((X7 ◇ ((X8 ◇ X9) ◇ X10)) ◇ (X9 ◇ X8)) ◇ X10))) ◇ X3) ◇ X7) ◇ (X0 ◇ X0)) = X1 := superpose eq460 eq731 -- forward demodulation 731,460
  have eq885 (X0 X1 X9 X10 : G) : (X1 ◇ X1) = (((X0 ◇ (X9 ◇ X10)) ◇ (X10 ◇ X9)) ◇ X0) := superpose eq789 eq790 -- forward demodulation 790,789
  have eq886 (X0 X2 X9 X10 : G) : (((X9 ◇ (X0 ◇ X2)) ◇ (X10 ◇ X10)) ◇ (X2 ◇ X0)) = X9 := superpose eq789 eq792 -- forward demodulation 792,789
  have eq889 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ (((X2 ◇ ((X3 ◇ ((X4 ◇ X5) ◇ X2)) ◇ (X5 ◇ X4))) ◇ (X6 ◇ X6)) ◇ X7)) ◇ X3) ◇ X7) ◇ (X0 ◇ X0)) = X1 := superpose eq619 eq799 -- forward demodulation 799,619
  have eq939 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq789 eq889 -- forward demodulation 889,789
  have eq1038 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : sK0 ≠ (sK1 ◇ (((((((((X0 ◇ (((X1 ◇ ((X2 ◇ ((X3 ◇ X4) ◇ X1)) ◇ (X4 ◇ X3))) ◇ (X5 ◇ X5)) ◇ X6)) ◇ X2) ◇ X6) ◇ (X7 ◇ X8)) ◇ (X8 ◇ X7)) ◇ X0) ◇ sK0) ◇ sK2) ◇ ((((((((X0 ◇ (((X1 ◇ ((X2 ◇ ((X3 ◇ X4) ◇ X1)) ◇ (X4 ◇ X3))) ◇ (X5 ◇ X5)) ◇ X6)) ◇ X2) ◇ X6) ◇ (X7 ◇ X8)) ◇ (X8 ◇ X7)) ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq11 eq628 -- superposition 628,11
  have eq1054 (X0 X7 X8 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ (X7 ◇ X8)) ◇ (X8 ◇ X7)) ◇ X0) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ (X7 ◇ X8)) ◇ (X8 ◇ X7)) ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq789 eq1038 -- forward demodulation 1038,789
  have eq1240 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ (X3 ◇ X2)))) = X0 := superpose eq939 eq6 -- superposition 6,939
  have eq1304 (X0 X2 X3 : G) : ((X0 ◇ (X3 ◇ X2)) ◇ (X2 ◇ X3)) = X0 := superpose eq460 eq1240 -- forward demodulation 1240,460
  have eq1425 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((((X1 ◇ X2) ◇ (sK1 ◇ (X2 ◇ X1))) ◇ ((X2 ◇ X1) ◇ sK1)) ◇ (X1 ◇ X2)) ◇ sK0) ◇ sK2) ◇ ((X0 ◇ X0) ◇ (sK2 ◇ ((X1 ◇ X2) ◇ (sK1 ◇ (X2 ◇ X1))))))) := superpose eq12 eq1054 -- superposition 1054,12
  have eq1426 (X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((((X1 ◇ X2) ◇ (sK1 ◇ (X2 ◇ X1))) ◇ ((X2 ◇ X1) ◇ sK1)) ◇ (X1 ◇ X2)) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X2) ◇ (sK1 ◇ (X2 ◇ X1))) ◇ sK2))) := superpose eq460 eq1425 -- forward demodulation 1425,460
  have eq1473 (X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X2) ◇ (sK1 ◇ (X2 ◇ X1))) ◇ sK2))) := superpose eq1304 eq1426 -- forward demodulation 1426,1304
  have eq1746 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X2) ◇ (sK1 ◇ (X2 ◇ X1))) ◇ sK2))) := superpose eq113 eq1473 -- superposition 1473,113
  have eq2762 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ ((X0 ◇ (sK1 ◇ ((X2 ◇ X2) ◇ X0))) ◇ sK2))) := superpose eq939 eq1746 -- superposition 1746,939
  have eq3735 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X6 ◇ X6) ◇ (X5 ◇ X1)) = ((((X1 ◇ X0) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (X2 ◇ X3)))) ◇ (X3 ◇ X2)) ◇ X5) := superpose eq886 eq12 -- superposition 12,886
  have eq3747 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ (X1 ◇ (X2 ◇ X3))) ◇ (X4 ◇ X4)) = ((X0 ◇ (X3 ◇ X2)) ◇ X1) := superpose eq886 eq619 -- superposition 619,886
  have eq3755 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X0 ◇ (X2 ◇ ((X3 ◇ ((X4 ◇ ((X5 ◇ X6) ◇ X3)) ◇ (X6 ◇ X5))) ◇ (X7 ◇ X7)))) ◇ (X8 ◇ X8)) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X4))) := superpose eq886 eq11 -- superposition 11,886
  have eq3832 (X0 X2 X3 X4 X5 X6 X7 X8 : G) : ((X0 ◇ X4) ◇ X2) = ((X0 ◇ (X2 ◇ ((X3 ◇ ((X4 ◇ ((X5 ◇ X6) ◇ X3)) ◇ (X6 ◇ X5))) ◇ (X7 ◇ X7)))) ◇ (X8 ◇ X8)) := superpose eq460 eq3755 -- forward demodulation 3755,460
  have eq3840 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ (X2 ◇ X3))) = ((X0 ◇ (X3 ◇ X2)) ◇ X1) := superpose eq939 eq3747 -- forward demodulation 3747,939
  have eq3843 (X0 X1 X2 X3 X5 X6 : G) : ((X6 ◇ X6) ◇ (X5 ◇ X1)) = ((((X1 ◇ X0) ◇ ((X2 ◇ X3) ◇ X0)) ◇ (X3 ◇ X2)) ◇ X5) := superpose eq460 eq3735 -- forward demodulation 3735,460
  have eq3958 (X0 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ (X2 ◇ ((X3 ◇ ((X4 ◇ ((X5 ◇ X6) ◇ X3)) ◇ (X6 ◇ X5))) ◇ (X7 ◇ X7)))) = ((X0 ◇ X4) ◇ X2) := superpose eq939 eq3832 -- forward demodulation 3832,939
  have eq3966 (X0 X1 X2 X3 X5 X6 : G) : ((X6 ◇ X6) ◇ (X5 ◇ X1)) = (((X1 ◇ X0) ◇ ((X2 ◇ X3) ◇ X0)) ◇ (X5 ◇ (X2 ◇ X3))) := superpose eq3840 eq3843 -- forward demodulation 3843,3840
  have eq4027 (X0 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ X4) ◇ X2) = (X0 ◇ (X2 ◇ (X3 ◇ ((X7 ◇ X7) ◇ ((X6 ◇ X5) ◇ (X4 ◇ ((X5 ◇ X6) ◇ X3))))))) := superpose eq3840 eq3958 -- forward demodulation 3958,3840
  have eq4033 (X0 X1 X2 X3 X5 X6 : G) : ((X6 ◇ X6) ◇ (X5 ◇ X1)) = ((X1 ◇ X0) ◇ ((X5 ◇ (X2 ◇ X3)) ◇ (X0 ◇ (X2 ◇ X3)))) := superpose eq3840 eq3966 -- forward demodulation 3966,3840
  have eq4091 (X0 X2 X3 X4 X5 X6 : G) : ((X0 ◇ X4) ◇ X2) = (X0 ◇ (X2 ◇ (X3 ◇ ((X4 ◇ ((X5 ◇ X6) ◇ X3)) ◇ (X6 ◇ X5))))) := superpose eq460 eq4027 -- forward demodulation 4027,460
  have eq4096 (X0 X1 X2 X3 X5 X6 : G) : ((X6 ◇ X6) ◇ (X5 ◇ X1)) = ((X1 ◇ X0) ◇ (X5 ◇ ((X0 ◇ (X2 ◇ X3)) ◇ (X3 ◇ X2)))) := superpose eq3840 eq4033 -- forward demodulation 4033,3840
  have eq4141 (X0 X2 X3 X4 X5 X6 : G) : ((X0 ◇ X4) ◇ X2) = (X0 ◇ (X2 ◇ (X3 ◇ (X4 ◇ ((X6 ◇ X5) ◇ (X3 ◇ (X5 ◇ X6))))))) := superpose eq3840 eq4091 -- forward demodulation 4091,3840
  have eq4145 (X0 X1 X5 X6 : G) : ((X6 ◇ X6) ◇ (X5 ◇ X1)) = ((X1 ◇ X0) ◇ (X5 ◇ X0)) := superpose eq1304 eq4096 -- forward demodulation 4096,1304
  have eq4186 (X0 X1 X5 : G) : (X1 ◇ X5) = ((X1 ◇ X0) ◇ (X5 ◇ X0)) := superpose eq460 eq4145 -- forward demodulation 4145,460
  have eq4384 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ ((X4 ◇ (sK1 ◇ ((((X0 ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1)) ◇ X0) ◇ X4))) ◇ sK2))) := superpose eq885 eq2762 -- superposition 2762,885
  have eq4435 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ (X4 ◇ (sK1 ◇ ((((X0 ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1)) ◇ X0) ◇ X4))))) := superpose eq4186 eq4384 -- forward demodulation 4384,4186
  have eq4467 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ (X4 ◇ (sK1 ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X0 ◇ (X1 ◇ X2))) ◇ X4))))) := superpose eq3840 eq4435 -- forward demodulation 4435,3840
  have eq4492 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ (X4 ◇ (sK1 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X4 ◇ ((X1 ◇ X2) ◇ X0))))))) := superpose eq3840 eq4467 -- forward demodulation 4467,3840
  have eq4514 (X3 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X3 ◇ X3) ◇ sK0)) := superpose eq4141 eq4492 -- forward demodulation 4492,4141
  have eq4532 (X3 : G) : sK0 ≠ (sK0 ◇ (X3 ◇ X3)) := superpose eq460 eq4514 -- forward demodulation 4514,460
  subsumption eq4532 eq939

theorem Equation42323216_implies_Equation68654183 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation68654183 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation69577454 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation69577454 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation69580266_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation69580266 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X0 ◇ X0) ◇ X3) ◇ X2)) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ (X0 ◇ X2)) ◇ (X4 ◇ ((X0 ◇ (((X0 ◇ X0) ◇ X5) ◇ X4)) ◇ X5))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ (((X0 ◇ X0) ◇ X3) ◇ X2)) ◇ X3)) ◇ ((X4 ◇ X0) ◇ (X4 ◇ X4)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ (((X0 ◇ (((X0 ◇ X0) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4))) ◇ X2) ◇ (X0 ◇ X4))) := superpose eq6 eq6 -- superposition 6,6
  have eq21 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6 eq8 -- superposition 8,6
  have eq93 (X0 X1 X2 X3 : G) : ((X1 ◇ X0) ◇ (X2 ◇ X2)) = ((X3 ◇ X3) ◇ (X0 ◇ X1)) := superpose eq21 eq21 -- superposition 21,21
  have eq113 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X0 ◇ (X1 ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2))))) = X1 := superpose eq21 eq6 -- superposition 6,21
  have eq115 (X0 X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ ((X0 ◇ ((X1 ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ X2)) ◇ (X3 ◇ (X1 ◇ (X4 ◇ X4))))) = X3 := superpose eq21 eq8 -- superposition 8,21
  have eq131 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ (X1 ◇ (X4 ◇ X4))) ◇ (X0 ◇ ((X1 ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ X2))) = X3 := superpose eq21 eq115 -- forward demodulation 115,21
  have eq133 (X0 X1 X2 : G) : ((X1 ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2))) ◇ X0) = X1 := superpose eq21 eq113 -- forward demodulation 113,21
  have eq147 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq21 eq93 -- forward demodulation 93,21
  have eq172 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ (((X3 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ X0))) ◇ X4) ◇ (X3 ◇ (((X5 ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X7))) ◇ X6) ◇ (X5 ◇ X7))))) := superpose eq10 eq10 -- superposition 10,10
  have eq175 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ (((X3 ◇ X0) ◇ (X3 ◇ X3)) ◇ (X3 ◇ ((X0 ◇ (X4 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ (X5 ◇ ((X4 ◇ (((X4 ◇ X4) ◇ X6) ◇ X5)) ◇ X6)))))) := superpose eq8 eq10 -- superposition 10,8
  have eq186 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (((((X2 ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4))) ◇ X3) ◇ (X2 ◇ X4)) ◇ ((X5 ◇ (X0 ◇ X0)) ◇ (X5 ◇ X5))) ◇ ((X6 ◇ X5) ◇ (X6 ◇ X6)))) = X6 := superpose eq10 eq9 -- superposition 9,10
  have eq187 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ (X4 ◇ X2)) ◇ ((((X5 ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X7))) ◇ X6) ◇ (X5 ◇ X7)) ◇ ((X4 ◇ (X0 ◇ X0)) ◇ (X4 ◇ X4)))))) = X3 := superpose eq10 eq8 -- superposition 8,10
  have eq190 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ (((X4 ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X6))) ◇ X5) ◇ (X4 ◇ X6)))) ◇ ((X7 ◇ X3) ◇ (X7 ◇ X7)))) = X7 := superpose eq10 eq9 -- superposition 9,10
  have eq193 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X2 ◇ X2))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ (((X4 ◇ X4) ◇ X5) ◇ X3)) ◇ X5)))) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq10 eq8 -- superposition 8,10
  have eq194 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X4 ◇ X4) = ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X6 ◇ ((((X2 ◇ (((X2 ◇ X2) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3))) ◇ X5) ◇ (((((X2 ◇ (((X2 ◇ X2) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3))) ◇ X5) ◇ ((X2 ◇ (((X2 ◇ X2) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3))) ◇ X5)) ◇ X7) ◇ X6)) ◇ X7))))) := superpose eq10 eq8 -- superposition 8,10
  have eq195 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3))) ◇ X2) ◇ (X1 ◇ X3)) ◇ (X4 ◇ X4)) = ((X5 ◇ X5) ◇ (X0 ◇ X0)) := superpose eq10 eq21 -- superposition 21,10
  have eq200 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X0) = ((((X1 ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3))) ◇ X2) ◇ (X1 ◇ X3)) ◇ (X4 ◇ X4)) := superpose eq21 eq195 -- forward demodulation 195,21
  have eq201 (X0 X2 X3 X4 X5 X6 X7 : G) : (X4 ◇ X4) = (((X0 ◇ X0) ◇ (X6 ◇ ((((X2 ◇ (((X2 ◇ X2) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3))) ◇ X5) ◇ (((((X2 ◇ (((X2 ◇ X2) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3))) ◇ X5) ◇ ((X2 ◇ (((X2 ◇ X2) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3))) ◇ X5)) ◇ X7) ◇ X6)) ◇ X7))) ◇ (X2 ◇ X3)) := superpose eq21 eq194 -- forward demodulation 194,21
  have eq202 (X0 X2 X3 X4 X5 : G) : (X0 ◇ X0) = (X3 ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X2 ◇ X2))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ (((X4 ◇ X4) ◇ X5) ◇ X3)) ◇ X5)))) := superpose eq21 eq193 -- forward demodulation 193,21
  have eq205 (X0 X2 X3 X4 X5 X6 X7 : G) : (((X7 ◇ X3) ◇ (X7 ◇ X7)) ◇ (X2 ◇ ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ (((X4 ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X6))) ◇ X5) ◇ (X4 ◇ X6))))) = X7 := superpose eq21 eq190 -- forward demodulation 190,21
  have eq208 (X0 X2 X3 X4 X5 X6 X7 : G) : (((X3 ◇ (X4 ◇ X2)) ◇ ((((X5 ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X7))) ◇ X6) ◇ (X5 ◇ X7)) ◇ ((X4 ◇ (X0 ◇ X0)) ◇ (X4 ◇ X4)))) ◇ X2) = X3 := superpose eq21 eq187 -- forward demodulation 187,21
  have eq209 (X0 X2 X3 X4 X5 X6 : G) : (((X6 ◇ X5) ◇ (X6 ◇ X6)) ◇ ((((X2 ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4))) ◇ X3) ◇ (X2 ◇ X4)) ◇ ((X5 ◇ (X0 ◇ X0)) ◇ (X5 ◇ X5)))) = X6 := superpose eq21 eq186 -- forward demodulation 186,21
  have eq220 (X0 X1 X3 X4 X5 X6 : G) : (X1 ◇ X1) = ((X3 ◇ ((X0 ◇ (X4 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ (X5 ◇ ((X4 ◇ (((X4 ◇ X4) ◇ X6) ◇ X5)) ◇ X6)))) ◇ ((X3 ◇ X0) ◇ (X3 ◇ X3))) := superpose eq21 eq175 -- forward demodulation 175,21
  have eq223 (X0 X1 X3 X4 X5 X6 X7 : G) : (X1 ◇ X1) = ((X3 ◇ (((X5 ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X7))) ◇ X6) ◇ (X5 ◇ X7))) ◇ ((X3 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ X0))) ◇ X4)) := superpose eq21 eq172 -- forward demodulation 172,21
  have eq235 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (((X1 ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3))) ◇ X2) ◇ (X1 ◇ X3)) := superpose eq147 eq200 -- forward demodulation 200,147
  have eq236 (X0 X2 X3 X4 X5 : G) : (X4 ◇ X4) = (((X2 ◇ (((X2 ◇ X2) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3))) ◇ X5) ◇ (X2 ◇ X3)) := superpose eq6 eq201 -- forward demodulation 201,6
  have eq237 (X0 X2 X3 X4 X5 : G) : (X0 ◇ X0) = (X3 ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X2 ◇ X2))) ◇ (X5 ◇ (X4 ◇ (((X4 ◇ X4) ◇ X5) ◇ X3))))) := superpose eq21 eq202 -- forward demodulation 202,21
  have eq240 (X0 X2 X3 X4 X5 X6 X7 : G) : (((X7 ◇ X3) ◇ (X7 ◇ X7)) ◇ (X2 ◇ ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ (((X4 ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X0 ◇ X0) ◇ X6))) ◇ X5) ◇ (X4 ◇ X6))))) = X7 := superpose eq21 eq205 -- forward demodulation 205,21
  have eq242 (X0 X2 X3 X4 X5 X6 X7 : G) : (((X3 ◇ (X4 ◇ X2)) ◇ ((((X5 ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X7))) ◇ X6) ◇ (X5 ◇ X7)) ◇ (X4 ◇ (X0 ◇ X0)))) ◇ X2) = X3 := superpose eq147 eq208 -- forward demodulation 208,147
  have eq243 (X0 X2 X3 X4 X5 X6 : G) : (((X6 ◇ X5) ◇ (X6 ◇ X6)) ◇ ((((X2 ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4))) ◇ X3) ◇ (X2 ◇ X4)) ◇ (X5 ◇ (X0 ◇ X0)))) = X6 := superpose eq147 eq209 -- forward demodulation 209,147
  have eq253 (X0 X1 X3 X4 X5 X6 : G) : (X1 ◇ X1) = ((X3 ◇ ((X0 ◇ (X4 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ (X5 ◇ ((X4 ◇ (((X4 ◇ X4) ◇ X6) ◇ X5)) ◇ X6)))) ◇ (X3 ◇ X0)) := superpose eq147 eq220 -- forward demodulation 220,147
  have eq255 (X0 X1 X3 X5 X6 X7 : G) : (X1 ◇ X1) = ((X3 ◇ (((X5 ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X7))) ◇ X6) ◇ (X5 ◇ X7))) ◇ X3) := superpose eq133 eq223 -- forward demodulation 223,133
  have eq264 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (((X1 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X0) ◇ X3))) ◇ X2) ◇ (X1 ◇ X3)) := superpose eq21 eq235 -- forward demodulation 235,21
  have eq265 (X0 X2 X3 X4 X5 : G) : (X4 ◇ X4) = (((X2 ◇ (((X2 ◇ X2) ◇ X5) ◇ ((X0 ◇ X0) ◇ X3))) ◇ X5) ◇ (X2 ◇ X3)) := superpose eq21 eq236 -- forward demodulation 236,21
  have eq266 (X0 X2 X3 X4 X5 : G) : (X0 ◇ X0) = (X3 ◇ (((X2 ◇ X2) ◇ X4) ◇ (X5 ◇ (X4 ◇ (((X4 ◇ X4) ◇ X5) ◇ X3))))) := superpose eq21 eq237 -- forward demodulation 237,21
  have eq267 (X0 X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ X3) ◇ (X2 ◇ ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ (((X4 ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X0 ◇ X0) ◇ X6))) ◇ X5) ◇ (X4 ◇ X6))))) = X7 := superpose eq147 eq240 -- forward demodulation 240,147
  have eq268 (X0 X2 X3 X4 X5 X6 X7 : G) : (((X3 ◇ (X4 ◇ X2)) ◇ ((((X5 ◇ (((X5 ◇ X5) ◇ X6) ◇ ((X0 ◇ X0) ◇ X7))) ◇ X6) ◇ (X5 ◇ X7)) ◇ (X4 ◇ (X0 ◇ X0)))) ◇ X2) = X3 := superpose eq21 eq242 -- forward demodulation 242,21
  have eq269 (X0 X2 X3 X4 X5 X6 : G) : (((X6 ◇ X5) ◇ (X6 ◇ X6)) ◇ ((((X2 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X4))) ◇ X3) ◇ (X2 ◇ X4)) ◇ (X5 ◇ (X0 ◇ X0)))) = X6 := superpose eq21 eq243 -- forward demodulation 243,21
  have eq279 (X0 X1 X3 : G) : (X1 ◇ X1) = ((X3 ◇ X0) ◇ (X3 ◇ X0)) := superpose eq131 eq253 -- forward demodulation 253,131
  have eq280 (X0 X1 X3 X5 X6 X7 : G) : (X1 ◇ X1) = ((X3 ◇ (((X5 ◇ (((X5 ◇ X5) ◇ X6) ◇ ((X0 ◇ X0) ◇ X7))) ◇ X6) ◇ (X5 ◇ X7))) ◇ X3) := superpose eq21 eq255 -- forward demodulation 255,21
  have eq286 (X0 X2 X3 X7 : G) : ((X7 ◇ X3) ◇ (X2 ◇ ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X0 ◇ X0)))) = X7 := superpose eq264 eq267 -- forward demodulation 267,264
  have eq287 (X0 X2 X3 X4 : G) : (((X3 ◇ (X4 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X4 ◇ (X0 ◇ X0)))) ◇ X2) = X3 := superpose eq264 eq268 -- forward demodulation 268,264
  have eq288 (X0 X5 X6 : G) : (((X6 ◇ X5) ◇ (X6 ◇ X6)) ◇ ((X0 ◇ X0) ◇ (X5 ◇ (X0 ◇ X0)))) = X6 := superpose eq264 eq269 -- forward demodulation 269,264
  have eq296 (X0 X1 X3 : G) : (X1 ◇ X1) = ((X3 ◇ (X0 ◇ X0)) ◇ X3) := superpose eq264 eq280 -- forward demodulation 280,264
  have eq299 (X0 X2 X3 X7 : G) : ((X7 ◇ X3) ◇ (X2 ◇ (X3 ◇ ((X0 ◇ X0) ◇ X2)))) = X7 := superpose eq147 eq286 -- forward demodulation 286,147
  have eq300 (X0 X2 X3 X4 : G) : (((X3 ◇ (X4 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X4)) ◇ X2) = X3 := superpose eq21 eq287 -- forward demodulation 287,21
  have eq301 (X0 X5 X6 : G) : (((X6 ◇ X5) ◇ (X6 ◇ X6)) ◇ ((X0 ◇ X0) ◇ X5)) = X6 := superpose eq21 eq288 -- forward demodulation 288,21
  have eq306 (X0 X5 X6 : G) : ((X6 ◇ X5) ◇ ((X0 ◇ X0) ◇ X5)) = X6 := superpose eq147 eq301 -- forward demodulation 301,147
  have eq357 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ X3))) = X2 := superpose eq279 eq6 -- superposition 6,279
  have eq360 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq279 eq21 -- superposition 21,279
  have eq364 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X3 ◇ X3)))) = X3 := superpose eq279 eq6 -- superposition 6,279
  have eq390 (X0 X2 X3 : G) : (((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X3 ◇ X3)) ◇ X2) = X3 := superpose eq21 eq364 -- forward demodulation 364,21
  have eq396 (X0 X2 X3 : G) : (((X2 ◇ (X0 ◇ X0)) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) = X2 := superpose eq21 eq357 -- forward demodulation 357,21
  have eq426 (X0 X2 X3 : G) : ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X2) = X3 := superpose eq147 eq390 -- forward demodulation 390,147
  have eq430 (X0 X2 : G) : (X2 ◇ (X0 ◇ X0)) = X2 := superpose eq306 eq396 -- forward demodulation 396,306
  have eq517 (X0 X1 X2 X3 X4 : G) : (X3 ◇ ((X2 ◇ (((X2 ◇ X2) ◇ X4) ◇ X3)) ◇ X4)) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) := superpose eq296 eq8 -- superposition 8,296
  have eq529 (X0 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ X2) = (X3 ◇ ((X2 ◇ (((X2 ◇ X2) ◇ X4) ◇ X3)) ◇ X4)) := superpose eq21 eq517 -- forward demodulation 517,21
  have eq716 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq360 eq7 -- superposition 7,360
  have eq841 (X0 X1 X2 : G) : ((X2 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X2 := superpose eq21 eq306 -- superposition 306,21
  have eq1958 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X2) ◇ (X0 ◇ X2)) ◇ X4))) ◇ (X0 ◇ X4))) := superpose eq299 eq6 -- superposition 6,299
  have eq1974 (X0 X2 X3 X4 : G) : (X0 ◇ X2) = ((X0 ◇ X4) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X2) ◇ (X0 ◇ X2)) ◇ X4)))) := superpose eq21 eq1958 -- forward demodulation 1958,21
  have eq2049 (X0 X2 X4 : G) : (X0 ◇ X2) = ((X0 ◇ X4) ◇ (X2 ◇ (X4 ◇ ((X0 ◇ X2) ◇ (X0 ◇ X2))))) := superpose eq21 eq1974 -- forward demodulation 1974,21
  have eq2089 (X0 X2 X4 : G) : (X0 ◇ X2) = ((X0 ◇ X4) ◇ (X2 ◇ X4)) := superpose eq430 eq2049 -- forward demodulation 2049,430
  have eq2188 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq426 eq716 -- superposition 716,426
  have eq2212 (X0 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq2089 eq2188 -- forward demodulation 2188,2089
  have eq2265 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq2089 eq2212 -- forward demodulation 2212,2089
  have eq2283 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq21 eq2265 -- forward demodulation 2265,21
  have eq2335 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) = ((X0 ◇ ((X4 ◇ X4) ◇ X2)) ◇ X3) := superpose eq426 eq300 -- superposition 300,426
  have eq2446 (X0 X2 X3 X4 : G) : (X0 ◇ (X3 ◇ X2)) = ((X0 ◇ ((X4 ◇ X4) ◇ X2)) ◇ X3) := superpose eq21 eq2335 -- forward demodulation 2335,21
  have eq2782 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X3) ◇ X4))) ◇ X2) = ((X0 ◇ X0) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X4))) := superpose eq265 eq306 -- superposition 306,265
  have eq2783 (X1 X2 X3 X4 X5 : G) : ((X1 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X3) ◇ X4))) ◇ X2) = ((X1 ◇ X4) ◇ (X5 ◇ X5)) := superpose eq21 eq2782 -- forward demodulation 2782,21
  have eq2954 (X1 X2 X3 X4 : G) : (X1 ◇ X4) = ((X1 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X3) ◇ X4))) ◇ X2) := superpose eq147 eq2783 -- forward demodulation 2783,147
  have eq3593 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ (((X2 ◇ X2) ◇ X3) ◇ X0))))) ◇ sK0) ◇ ((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ (((X2 ◇ X2) ◇ X3) ◇ X0))))) ◇ sK1))) := superpose eq266 eq2283 -- superposition 2283,266
  have eq4209 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3))) ◇ X1) ◇ (((X4 ◇ X4) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X0))) ◇ sK0) ◇ ((((X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3))) ◇ X1) ◇ (((X4 ◇ X4) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X0))) ◇ sK1))) := superpose eq6 eq3593 -- superposition 3593,6
  have eq4247 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3))) ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0))) ◇ sK0) ◇ ((((X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3))) ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0))) ◇ sK1))) := superpose eq21 eq4209 -- forward demodulation 4209,21
  have eq4338 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3))) ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0))) ◇ sK0) ◇ (((X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3))) ◇ X1) ◇ (sK1 ◇ (X3 ◇ X0))))) := superpose eq2446 eq4247 -- forward demodulation 4247,2446
  have eq4410 (X0 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X3) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0))) ◇ sK0) ◇ ((X0 ◇ X3) ◇ (sK1 ◇ (X3 ◇ X0))))) := superpose eq2954 eq4338 -- forward demodulation 4338,2954
  have eq4473 (X0 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X3) ◇ (sK0 ◇ (X3 ◇ X0))) ◇ ((X0 ◇ X3) ◇ (sK1 ◇ (X3 ◇ X0))))) := superpose eq2446 eq4410 -- forward demodulation 4410,2446
  have eq7719 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ sK1) ◇ X1) ◇ (sK0 ◇ (X1 ◇ ((X0 ◇ X0) ◇ sK1)))) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq299 eq4473 -- superposition 4473,299
  have eq18701 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ (sK0 ◇ ((X1 ◇ (sK1 ◇ ((X2 ◇ X2) ◇ X1))) ◇ ((X0 ◇ X0) ◇ sK1)))) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq299 eq7719 -- superposition 7719,299
  have eq18769 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ (sK1 ◇ ((X2 ◇ X2) ◇ X1))) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq21 eq18701 -- forward demodulation 18701,21
  have eq18792 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ (sK1 ◇ ((X2 ◇ X2) ◇ X1))) ◇ (sK0 ◇ sK1)) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq2446 eq18769 -- forward demodulation 18769,2446
  have eq19559 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ ((X2 ◇ X2) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1) ◇ sK1))) ◇ (X0 ◇ X0)) ◇ (sK0 ◇ sK1)) ◇ ((X3 ◇ X3) ◇ sK1))) := superpose eq266 eq18792 -- superposition 18792,266
  have eq19585 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ ((X0 ◇ X0) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1) ◇ sK1))) ◇ (sK0 ◇ sK1)) ◇ ((X3 ◇ X3) ◇ sK1))) := superpose eq2446 eq19559 -- forward demodulation 19559,2446
  have eq19615 (X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((X1 ◇ ((sK0 ◇ sK1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1) ◇ sK1))) ◇ ((X3 ◇ X3) ◇ sK1))) := superpose eq2446 eq19585 -- forward demodulation 19585,2446
  have eq19636 (X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((X1 ◇ (sK0 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1))) ◇ ((X3 ◇ X3) ◇ sK1))) := superpose eq2089 eq19615 -- forward demodulation 19615,2089
  have eq19648 (X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((X1 ◇ (sK0 ◇ ((X2 ◇ X2) ◇ X1))) ◇ ((X3 ◇ X3) ◇ sK1))) := superpose eq21 eq19636 -- forward demodulation 19636,21
  have eq20316 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X0) ◇ (sK0 ◇ (X0 ◇ X1))) ◇ ((X2 ◇ X2) ◇ sK1))) := superpose eq841 eq19648 -- superposition 19648,841
  have eq21037 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ (X2 ◇ (((X2 ◇ X2) ◇ X1) ◇ sK0))) ◇ ((X3 ◇ X3) ◇ X2)) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ X4) ◇ sK1))) := superpose eq266 eq20316 -- superposition 20316,266
  have eq21063 (X0 X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ (X2 ◇ (((X2 ◇ X2) ◇ X1) ◇ sK0))) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((X4 ◇ X4) ◇ sK1))) := superpose eq2446 eq21037 -- forward demodulation 21037,2446
  have eq21097 (X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ ((X1 ◇ (X2 ◇ (((X2 ◇ X2) ◇ X1) ◇ sK0))) ◇ (((X4 ◇ X4) ◇ sK1) ◇ X2))) := superpose eq2446 eq21063 -- forward demodulation 21063,2446
  have eq32932 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((X2 ◇ ((X1 ◇ sK1) ◇ ((((X1 ◇ sK1) ◇ (X1 ◇ sK1)) ◇ X2) ◇ sK0))) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq2089 eq21097 -- superposition 21097,2089
  have eq33079 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((X2 ◇ ((X1 ◇ sK1) ◇ (((X1 ◇ X1) ◇ X2) ◇ sK0))) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq2089 eq32932 -- forward demodulation 32932,2089
  have eq34183 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ (X0 ◇ sK1)) ◇ ((X2 ◇ X2) ◇ X0))) := superpose eq21 eq33079 -- superposition 33079,21
  have eq34220 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ (X0 ◇ sK1)) ◇ ((X2 ◇ X2) ◇ X0))) := superpose eq21 eq34183 -- forward demodulation 34183,21
  have eq34453 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ (((X2 ◇ X2) ◇ X0) ◇ sK1)) ◇ X0)) := superpose eq306 eq34220 -- superposition 34220,306
  have eq37663 (X0 X1 : G) : sK0 ≠ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ sK0)) := superpose eq529 eq34453 -- superposition 34453,529
  have eq37668 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq21 eq37663 -- forward demodulation 37663,21
  subsumption eq37668 eq430

theorem Equation42323216_implies_Equation69580266 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation69580266 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation69581164_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation69581164 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ (X0 ◇ X2)) ◇ (X4 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X5) ◇ X4)) ◇ X5))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X3)) ◇ ((X4 ◇ X0) ◇ ((X2 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X3)) ◇ (X2 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X3)))))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)) ◇ X4))) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6 eq10 -- forward demodulation 10,6
  have eq14 (X0 X1 X2 X3 : G) : ((X1 ◇ X0) ◇ (X2 ◇ X2)) = ((X3 ◇ X3) ◇ (X0 ◇ X1)) := superpose eq11 eq11 -- superposition 11,11
  have eq17 (X0 X1 X2 : G) : (((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ X1)) ◇ X2) ◇ X1) = X0 := superpose eq11 eq6 -- superposition 6,11
  have eq21 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X0 ◇ (X1 ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0) ◇ (X2 ◇ X2))))) = X1 := superpose eq11 eq6 -- superposition 6,11
  have eq25 (X0 X1 X2 : G) : ((X1 ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0) ◇ (X2 ◇ X2))) ◇ X0) = X1 := superpose eq11 eq21 -- forward demodulation 21,11
  have eq30 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq11 eq14 -- forward demodulation 14,11
  have eq31 (X0 X1 X2 : G) : ((X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ X2))) ◇ X0) = X1 := superpose eq11 eq25 -- forward demodulation 25,11
  have eq32 (X0 X1 X2 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X1 := superpose eq30 eq31 -- forward demodulation 31,30
  have eq108 (X0 X6 : G) : (X0 ◇ (X6 ◇ X6)) = X0 := superpose eq8 eq30 -- superposition 30,8
  have eq116 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq30 eq11 -- superposition 11,30
  have eq320 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ X2) ◇ X0) := superpose eq108 eq11 -- superposition 11,108
  have eq395 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X2))) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X5 ◇ ((X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ X5)) ◇ X6))))) := superpose eq32 eq8 -- superposition 8,32
  have eq404 (X0 X2 X3 X4 X5 X6 : G) : (X0 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X2))) = ((X0 ◇ (X5 ◇ ((X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ X5)) ◇ X6))) ◇ X2) := superpose eq11 eq395 -- forward demodulation 395,11
  have eq426 (X0 X2 X4 X5 X6 : G) : ((X0 ◇ (X5 ◇ ((X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ X5)) ◇ X6))) ◇ X2) = (X0 ◇ (X2 ◇ X4)) := superpose eq11 eq404 -- forward demodulation 404,11
  have eq489 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq116 eq7 -- superposition 7,116
  have eq502 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ X3) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ X3))) := superpose eq116 eq6 -- superposition 6,116
  have eq513 (X0 X2 X3 : G) : (((X2 ◇ X2) ◇ X3) ◇ X2) = (((X0 ◇ X0) ◇ X3) ◇ X2) := superpose eq11 eq502 -- forward demodulation 502,11
  have eq657 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq32 eq489 -- superposition 489,32
  have eq658 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK2 ◇ sK2) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq513 eq657 -- forward demodulation 657,513
  have eq693 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X1) = (((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ (((X2 ◇ X2) ◇ X4) ◇ X2)) ◇ X4)) ◇ ((X0 ◇ X3) ◇ ((X2 ◇ ((X3 ◇ (((X2 ◇ X2) ◇ X4) ◇ X2)) ◇ X4)) ◇ (X2 ◇ ((X3 ◇ (((X2 ◇ X2) ◇ X4) ◇ X2)) ◇ X4)))))) ◇ X1) := superpose eq9 eq17 -- superposition 17,9
  have eq745 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X1) = ((((X0 ◇ X3) ◇ ((X2 ◇ ((X3 ◇ (((X2 ◇ X2) ◇ X4) ◇ X2)) ◇ X4)) ◇ (X2 ◇ ((X3 ◇ (((X2 ◇ X2) ◇ X4) ◇ X2)) ◇ X4)))) ◇ (X2 ◇ ((X3 ◇ (((X2 ◇ X2) ◇ X4) ◇ X2)) ◇ X4))) ◇ X1) := superpose eq11 eq693 -- forward demodulation 693,11
  have eq772 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X1) = (((X0 ◇ X3) ◇ ((X2 ◇ ((X3 ◇ (((X2 ◇ X2) ◇ X4) ◇ X2)) ◇ X4)) ◇ (X2 ◇ ((X3 ◇ (((X2 ◇ X2) ◇ X4) ◇ X2)) ◇ X4)))) ◇ (X1 ◇ X3)) := superpose eq426 eq745 -- forward demodulation 745,426
  have eq778 (X0 X1 X3 : G) : (X0 ◇ X1) = ((X0 ◇ X3) ◇ (X1 ◇ X3)) := superpose eq30 eq772 -- forward demodulation 772,30
  have eq782 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq116 eq658 -- superposition 658,116
  have eq790 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq778 eq782 -- forward demodulation 782,778
  have eq2183 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X3))) = ((X1 ◇ X3) ◇ X0) := superpose eq32 eq778 -- superposition 778,32
  have eq3139 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ ((X2 ◇ X2) ◇ sK1))) := superpose eq320 eq790 -- superposition 790,320
  have eq3205 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0)) := superpose eq2183 eq3139 -- forward demodulation 3139,2183
  have eq3384 (X0 X1 : G) : sK0 ≠ (sK0 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq11 eq3205 -- forward demodulation 3205,11
  have eq3488 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq11 eq3384 -- forward demodulation 3384,11
  subsumption eq3488 eq108

theorem Equation42323216_implies_Equation69581164 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation69581164 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation42323216_implies_Equation68189996
#print axioms HNAllLaws.Equation68190031_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation68190031
#print axioms HNAllLaws.Equation42323216_implies_Equation68653446
#print axioms HNAllLaws.Equation42323216_implies_Equation68653573
#print axioms HNAllLaws.Equation42323216_implies_Equation68653719
#print axioms HNAllLaws.Equation68653865_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation68653865
#print axioms HNAllLaws.Equation68654183_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation68654183
#print axioms HNAllLaws.Equation42323216_implies_Equation69577454
#print axioms HNAllLaws.Equation69580266_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation69580266
#print axioms HNAllLaws.Equation69581164_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation69581164
