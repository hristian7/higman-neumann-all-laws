import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation48273682_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation48273682 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq7 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X2) ◇ X1)) ◇ (X2 ◇ X3))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ X0) ◇ ((X4 ◇ X3) ◇ (X2 ◇ X2))) ◇ (X3 ◇ X4)) = (X1 ◇ ((X0 ◇ ((X5 ◇ X2) ◇ X1)) ◇ (X2 ◇ X5))) := superpose eq7 eq7 -- superposition 7,7
  have eq38 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X0 ◇ ((X1 ◇ ((X2 ◇ X3) ◇ X0)) ◇ (X3 ◇ X2)))) = X1 := superpose eq8 eq7 -- superposition 7,8
  have eq45 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X3 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X3)) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq54 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ ((X3 ◇ X1) ◇ X2)) ◇ (X1 ◇ X3))) ◇ ((X4 ◇ X0) ◇ (X1 ◇ X1)))) = X4 := superpose eq38 eq38 -- superposition 38,38
  have eq106 (X0 X1 X2 X3 X4 : G) : ((((X3 ◇ X1) ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X0)) ◇ ((X2 ◇ (X3 ◇ X1)) ◇ (X4 ◇ X4))) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X1 ◇ X3)))) := superpose eq45 eq38 -- superposition 38,45
  have eq297 (X0 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) := superpose eq54 eq38 -- superposition 38,54
  have eq322 (X0 X1 X2 : G) : (X0 ◇ X0) = (X1 ◇ (((X0 ◇ X0) ◇ ((X2 ◇ X0) ◇ X1)) ◇ (X0 ◇ X2))) := superpose eq297 eq8 -- superposition 8,297
  have eq323 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq297 eq7 -- superposition 7,297
  have eq360 (X0 X1 X2 : G) : (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X0)) = X2 := superpose eq297 eq45 -- superposition 45,297
  have eq364 (X0 X2 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ (X0 ◇ X0)) = X2 := superpose eq106 eq360 -- forward demodulation 360,106
  have eq372 (X0 X2 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (X0 ◇ X0)) = X2 := superpose eq323 eq364 -- forward demodulation 364,323
  have eq373 (X0 X2 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X2 ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0)) = X2 := superpose eq323 eq372 -- forward demodulation 372,323
  have eq530 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ (X1 ◇ X1)) ◇ X0) := superpose eq373 eq322 -- superposition 322,373
  have eq602 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq530 eq530 -- superposition 530,530
  have eq619 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (X1 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq530 eq322 -- superposition 322,530
  have eq653 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (X1 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq530 eq619 -- forward demodulation 619,530
  have eq664 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq323 eq653 -- forward demodulation 653,323
  have eq678 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X0))) ◇ (X1 ◇ X2)) := superpose eq602 eq45 -- superposition 45,602
  have eq781 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X1)) = (((X0 ◇ X0) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X0))) ◇ (X1 ◇ X2)) := superpose eq664 eq45 -- superposition 45,664
  have eq827 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq678 eq781 -- forward demodulation 781,678
  have eq843 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq827 eq7 -- superposition 7,827
  have eq877 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) := superpose eq827 eq373 -- superposition 373,827
  have eq906 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2))) ◇ (X0 ◇ X0)) = X3 := superpose eq827 eq45 -- superposition 45,827
  have eq917 (X0 X1 X3 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X3 ◇ (X1 ◇ X1)))) ◇ (X0 ◇ X0)) = X3 := superpose eq106 eq906 -- forward demodulation 906,106
  have eq931 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq678 eq877 -- forward demodulation 877,678
  have eq954 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X3 ◇ (X1 ◇ X1)))) = X3 := superpose eq843 eq917 -- forward demodulation 917,843
  have eq978 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X3)) = X3 := superpose eq843 eq954 -- forward demodulation 954,843
  have eq1039 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)))) = X3 := superpose eq843 eq38 -- superposition 38,843
  have eq1086 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X1 ◇ X1))) ◇ X0) = X2 := superpose eq843 eq45 -- superposition 45,843
  have eq1096 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X0) = X2 := superpose eq843 eq1086 -- forward demodulation 1086,843
  have eq1113 (X0 X1 X3 : G) : ((X3 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X3 := superpose eq978 eq1039 -- forward demodulation 1039,978
  have eq1127 (X0 X2 X3 : G) : ((X2 ◇ ((X3 ◇ X3) ◇ X0)) ◇ X0) = X2 := superpose eq978 eq1096 -- forward demodulation 1096,978
  have eq1242 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq931 eq6 -- superposition 6,931
  have eq1461 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X0) ◇ ((((X2 ◇ X2) ◇ X3) ◇ X0) ◇ (X2 ◇ X2))) = X3 := superpose eq978 eq7 -- superposition 7,978
  have eq1471 (X0 X1 X2 : G) : ((X0 ◇ (X1 ◇ X1)) ◇ X2) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X0)) := superpose eq978 eq38 -- superposition 38,978
  have eq1565 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ (X1 ◇ X1)) ◇ X2) := superpose eq843 eq1471 -- forward demodulation 1471,843
  have eq1575 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) = X3 := superpose eq843 eq1461 -- forward demodulation 1461,843
  have eq1632 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq843 eq1565 -- forward demodulation 1565,843
  have eq1696 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ X1) ◇ ((X5 ◇ X4) ◇ (X3 ◇ X3))) = ((X0 ◇ ((X1 ◇ ((X2 ◇ X3) ◇ X0)) ◇ (X3 ◇ X2))) ◇ (X5 ◇ X4)) := superpose eq8 eq1113 -- superposition 1113,8
  have eq1755 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X1 ◇ X3)))) = (X0 ◇ (X2 ◇ (X3 ◇ X1))) := superpose eq1113 eq38 -- superposition 38,1113
  have eq1795 (X0 X1 X2 X3 : G) : (X0 ◇ (X2 ◇ (X3 ◇ X1))) = ((X0 ◇ (X1 ◇ X3)) ◇ X2) := superpose eq1632 eq1755 -- forward demodulation 1755,1632
  have eq1825 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ X1) ◇ (X5 ◇ X4)) = ((X0 ◇ ((X1 ◇ ((X2 ◇ X3) ◇ X0)) ◇ (X3 ◇ X2))) ◇ (X5 ◇ X4)) := superpose eq843 eq1696 -- forward demodulation 1696,843
  have eq1875 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ X1) ◇ (X5 ◇ X4)) = (X0 ◇ ((X5 ◇ X4) ◇ ((X3 ◇ X2) ◇ (X1 ◇ ((X2 ◇ X3) ◇ X0))))) := superpose eq1795 eq1825 -- forward demodulation 1825,1795
  have eq2025 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK0)) ◇ sK1) ◇ sK2))) := superpose eq1127 eq1242 -- superposition 1242,1127
  have eq2106 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ sK0) ◇ (sK1 ◇ (sK0 ◇ (X0 ◇ X0)))) ◇ sK2))) := superpose eq1795 eq2025 -- forward demodulation 2025,1795
  have eq2176 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK0) ◇ (sK2 ◇ ((sK0 ◇ (X0 ◇ X0)) ◇ sK1))))) := superpose eq1795 eq2106 -- forward demodulation 2106,1795
  have eq2226 (X0 : G) : sK0 ≠ (((sK2 ◇ sK2) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK0) ◇ sK2)) := superpose eq1875 eq2176 -- forward demodulation 2176,1875
  subsumption eq2226 eq1575

theorem Equation42323216_implies_Equation48273682 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation48273682 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation48273989_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation48273989 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X4) ◇ X1)) ◇ (X4 ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X3 ◇ X3) ◇ X0) ◇ ((X4 ◇ X5) ◇ (X2 ◇ X2))) ◇ (X5 ◇ X4)) = (X1 ◇ ((X0 ◇ ((X6 ◇ X7) ◇ X1)) ◇ (X7 ◇ X6))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X5))) ◇ (X3 ◇ X2)) ◇ ((((X6 ◇ X6) ◇ X7) ◇ X0) ◇ (X5 ◇ X4))) = X7 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X2) ◇ (X0 ◇ (((X2 ◇ X1) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X5 ◇ X5) ◇ X0)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq20 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((X1 ◇ X0) ◇ (X2 ◇ ((X0 ◇ X1) ◇ ((X4 ◇ X4) ◇ X2)))) := superpose eq6 eq11 -- superposition 11,6
  have eq24 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X0) ◇ ((X4 ◇ X4) ◇ ((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)))) = X3 := superpose eq6 eq11 -- superposition 11,6
  have eq25 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X0 ◇ (X1 ◇ X1)) ◇ X0) := superpose eq6 eq11 -- superposition 11,6
  have eq71 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ (X0 ◇ ((X1 ◇ ((X2 ◇ X3) ◇ X0)) ◇ (X3 ◇ X2)))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq88 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X5))) ◇ (X4 ◇ X3)) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq103 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq25 eq25 -- superposition 25,25
  have eq295 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq103 eq7 -- superposition 7,103
  have eq439 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ X0) = ((X1 ◇ ((X3 ◇ X4) ◇ (((X5 ◇ X5) ◇ X0) ◇ (X2 ◇ X2)))) ◇ (X4 ◇ X3)) := superpose eq10 eq6 -- superposition 6,10
  have eq478 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq25 eq295 -- superposition 295,25
  have eq622 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ (X2 ◇ X2)) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ (X2 ◇ X2)) ◇ sK1) ◇ sK2))) := superpose eq25 eq478 -- superposition 478,25
  have eq1058 (X0 X1 X2 X4 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X0)) = ((X4 ◇ X4) ◇ (X2 ◇ X1)) := superpose eq20 eq24 -- superposition 24,20
  have eq1074 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X0 ◇ (X3 ◇ X3)) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X2) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X2 ◇ (X1 ◇ X1))))) = X6 := superpose eq24 eq10 -- superposition 10,24
  have eq1077 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ (X0 ◇ (X4 ◇ X4))) = X1 := superpose eq24 eq6 -- superposition 6,24
  have eq1104 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq24 eq6 -- superposition 6,24
  have eq1157 (X0 X1 X2 X3 : G) : (((X1 ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X0) = X1 := superpose eq1104 eq1077 -- forward demodulation 1077,1104
  have eq1160 (X0 X2 X3 X4 X5 X6 : G) : ((X0 ◇ (X3 ◇ X3)) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X2) ◇ (((X4 ◇ X4) ◇ X0) ◇ X2))) = X6 := superpose eq1104 eq1074 -- forward demodulation 1074,1104
  have eq1167 (X1 X2 X4 : G) : (X1 ◇ X2) = ((X4 ◇ X4) ◇ (X2 ◇ X1)) := superpose eq1104 eq1058 -- forward demodulation 1058,1104
  have eq1205 (X0 X1 X3 : G) : ((X1 ◇ ((X3 ◇ X3) ◇ X0)) ◇ X0) = X1 := superpose eq1104 eq1157 -- forward demodulation 1157,1104
  have eq1208 (X0 X2 X4 X5 X6 : G) : (X0 ◇ ((((X5 ◇ X5) ◇ X6) ◇ X2) ◇ (((X4 ◇ X4) ◇ X0) ◇ X2))) = X6 := superpose eq1104 eq1160 -- forward demodulation 1160,1104
  have eq4138 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X0)) ◇ ((X2 ◇ (X5 ◇ X6)) ◇ (X7 ◇ X7))) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X6 ◇ X5)))) := superpose eq88 eq71 -- superposition 71,88
  have eq4221 (X0 X2 X3 X4 X5 X6 X7 : G) : (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X0)) ◇ ((X2 ◇ (X5 ◇ X6)) ◇ (X7 ◇ X7))) = ((X0 ◇ (X6 ◇ X5)) ◇ X2) := superpose eq1167 eq4138 -- forward demodulation 4138,1167
  have eq4406 (X0 X2 X3 X4 X5 X6 : G) : ((X0 ◇ (X6 ◇ X5)) ◇ X2) = (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X0)) ◇ (X2 ◇ (X5 ◇ X6))) := superpose eq1104 eq4221 -- forward demodulation 4221,1104
  have eq4549 (X0 X2 X4 X5 X6 : G) : ((X0 ◇ (X6 ◇ X5)) ◇ X2) = ((X0 ◇ (X4 ◇ X4)) ◇ (X2 ◇ (X5 ◇ X6))) := superpose eq1167 eq4406 -- forward demodulation 4406,1167
  have eq4651 (X0 X2 X5 X6 : G) : ((X0 ◇ (X6 ◇ X5)) ◇ X2) = (X0 ◇ (X2 ◇ (X5 ◇ X6))) := superpose eq1104 eq4549 -- forward demodulation 4549,1104
  have eq8844 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2) ◇ (X3 ◇ X3)) ◇ sK0) ◇ sK2) ◇ ((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2) ◇ (X3 ◇ X3)) ◇ sK1) ◇ sK2))) := superpose eq439 eq622 -- superposition 622,439
  have eq9021 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2) ◇ (X3 ◇ X3)) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2) ◇ (sK1 ◇ (X3 ◇ X3))) ◇ sK2))) := superpose eq4651 eq8844 -- forward demodulation 8844,4651
  have eq9273 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2) ◇ (X3 ◇ X3)) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2) ◇ (sK2 ◇ ((X3 ◇ X3) ◇ sK1))))) := superpose eq4651 eq9021 -- forward demodulation 9021,4651
  have eq9504 (X0 X3 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X3 ◇ X3)) ◇ sK0) ◇ sK2) ◇ ((X0 ◇ X0) ◇ (sK2 ◇ ((X3 ◇ X3) ◇ sK1))))) := superpose eq1205 eq9273 -- forward demodulation 9273,1205
  have eq9711 (X0 X3 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X3 ◇ X3)) ◇ sK0) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq1167 eq9504 -- forward demodulation 9504,1167
  have eq9884 (X0 X3 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (sK0 ◇ (X3 ◇ X3))) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq4651 eq9711 -- forward demodulation 9711,4651
  have eq10018 (X3 : G) : sK0 ≠ (sK0 ◇ (X3 ◇ X3)) := superpose eq1208 eq9884 -- forward demodulation 9884,1208
  subsumption eq10018 eq1104

theorem Equation42323216_implies_Equation48273989 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation48273989 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation58075659_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation58075659 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X3 ◇ X3))) ◇ X5))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((X0 ◇ X0) ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X3) ◇ X4))) ◇ X2) ◇ ((((X5 ◇ X5) ◇ X5) ◇ X0) ◇ X4)) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq16 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq6 eq8 -- superposition 8,6
  have eq20 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X3 ◇ X3) ◇ X3) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ X4) ◇ ((X5 ◇ X5) ◇ X6))) ◇ X4) ◇ ((((X7 ◇ X7) ◇ X7) ◇ X3) ◇ X6)) = X7 := superpose eq9 eq9 -- superposition 9,9
  have eq31 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ ((((X0 ◇ X0) ◇ X0) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X7 ◇ X7) ◇ X7) ◇ X1))) ◇ X6)))) ◇ X3) ◇ X0) = X7 := superpose eq6 eq9 -- superposition 9,6
  have eq33 (X0 X1 X2 : G) : (((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (X1 ◇ X1)) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq35 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ ((((X4 ◇ X4) ◇ X4) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ X5) ◇ X3)) ◇ X5)) = X4 := superpose eq9 eq6 -- superposition 6,9
  have eq38 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X3 ◇ ((((X4 ◇ X4) ◇ X4) ◇ (X5 ◇ X3)) ◇ ((((X5 ◇ X5) ◇ X5) ◇ (((X6 ◇ X6) ◇ X7) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)))) ◇ X7))) = X4 := superpose eq9 eq8 -- superposition 8,9
  have eq39 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X3 ◇ ((((X4 ◇ X4) ◇ X4) ◇ (X5 ◇ X3)) ◇ ((((X5 ◇ X5) ◇ X5) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ X6) ◇ (X7 ◇ X7))) ◇ X6))) = X4 := superpose eq9 eq8 -- superposition 8,9
  have eq53 (X0 X1 X2 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = X2 := superpose eq16 eq6 -- superposition 6,16
  have eq145 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ X1) ◇ X0) ◇ (X2 ◇ X2)) ◇ ((((X3 ◇ X3) ◇ X3) ◇ X1) ◇ X0)) = X3 := superpose eq9 eq20 -- superposition 20,9
  have eq453 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq35 eq38 -- superposition 38,35
  have eq532 (X0 X1 X2 X3 : G) : (X3 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1))) = X3 := superpose eq9 eq453 -- superposition 453,9
  have eq579 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1)) = X3 := superpose eq453 eq6 -- superposition 6,453
  have eq632 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = X2 := superpose eq453 eq53 -- superposition 53,453
  have eq696 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0))) = X2 := superpose eq453 eq632 -- forward demodulation 632,453
  have eq779 (X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X2)) = X2 := superpose eq453 eq696 -- forward demodulation 696,453
  have eq1230 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ ((X3 ◇ X3) ◇ X3)) = X3 := superpose eq9 eq779 -- superposition 779,9
  have eq1240 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((X1 ◇ X1) ◇ X0) := superpose eq779 eq779 -- superposition 779,779
  have eq1241 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq453 eq779 -- superposition 779,453
  have eq1335 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := superpose eq453 eq1241 -- forward demodulation 1241,453
  have eq2134 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1335 eq7 -- superposition 7,1335
  have eq3997 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((X2 ◇ X2) ◇ X1) := superpose eq1240 eq1240 -- superposition 1240,1240
  have eq4162 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq1240 eq2134 -- superposition 2134,1240
  have eq4475 (X0 X1 X2 : G) : (((((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) = X2 := superpose eq39 eq31 -- superposition 31,39
  have eq4504 (X0 X1 X2 : G) : ((((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1) = X2 := superpose eq532 eq4475 -- forward demodulation 4475,532
  have eq4589 (X0 X1 X2 : G) : ((X2 ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1) = X2 := superpose eq1230 eq4504 -- forward demodulation 4504,1230
  have eq7784 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X2)) = (X2 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X5))) ◇ X4))) := superpose eq4589 eq8 -- superposition 8,4589
  have eq7837 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X2)) = (X2 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X1) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4))) := superpose eq453 eq7784 -- forward demodulation 7784,453
  have eq7917 (X0 X1 X2 : G) : (X2 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X2)) := superpose eq579 eq7837 -- forward demodulation 7837,579
  have eq8232 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (((((X2 ◇ X2) ◇ X2) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ (X3 ◇ X3)) ◇ (((X0 ◇ X1) ◇ X2) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) := superpose eq7917 eq33 -- superposition 33,7917
  have eq8264 (X0 X1 X2 : G) : ((X2 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X2 := superpose eq7917 eq4589 -- superposition 4589,7917
  have eq8438 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (((((X2 ◇ X2) ◇ X2) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X1) ◇ X2)) := superpose eq453 eq8232 -- forward demodulation 8232,453
  have eq8512 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = ((((X2 ◇ X2) ◇ X2) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ ((X0 ◇ X1) ◇ X2)) := superpose eq453 eq8438 -- forward demodulation 8438,453
  have eq8541 (X0 X1 X2 : G) : (X1 ◇ X0) = (((X2 ◇ X2) ◇ X2) ◇ ((X0 ◇ X1) ◇ X2)) := superpose eq453 eq8512 -- forward demodulation 8512,453
  have eq9170 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ X1) ◇ X2) ◇ (X3 ◇ X3)) = (X0 ◇ (X2 ◇ (((X0 ◇ X0) ◇ X0) ◇ X1))) := superpose eq145 eq8264 -- superposition 8264,145
  have eq9395 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X1) ◇ X2) = (X0 ◇ (X2 ◇ (((X0 ◇ X0) ◇ X0) ◇ X1))) := superpose eq453 eq9170 -- forward demodulation 9170,453
  have eq11087 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq3997 eq4162 -- superposition 4162,3997
  have eq11124 (X0 X1 : G) : sK0 ≠ (((sK2 ◇ sK2) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ sK2)) := superpose eq9395 eq11087 -- forward demodulation 11087,9395
  have eq11324 (X0 X1 : G) : sK0 ≠ (sK0 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq8541 eq11124 -- forward demodulation 11124,8541
  have eq11408 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq453 eq11324 -- forward demodulation 11324,453
  subsumption eq11408 eq453

theorem Equation42323216_implies_Equation58075659 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation58075659 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation58095929_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation58095929 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X1))) ◇ X3) = (X1 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X5) ◇ X1)) ◇ X5)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X1)) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X3 ◇ X3))) ◇ X5))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 : G) : (X0 ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)))) = X1 := superpose eq6 eq6 -- superposition 6,6
  have eq14 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X1))) ◇ X3) = (X1 ◇ ((X0 ◇ X0) ◇ (((X4 ◇ X4) ◇ X1) ◇ X0))) := superpose eq6 eq11 -- superposition 11,6
  have eq36 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ X3))) ◇ X6) = (X3 ◇ ((X4 ◇ (X0 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ X2))) ◇ (((X7 ◇ X7) ◇ X3) ◇ (X0 ◇ X0)))) := superpose eq8 eq8 -- superposition 8,8
  have eq44 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X3))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq45 (X0 X1 X2 X3 X4 X5 : G) : (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ X2)) ◇ X5)) := superpose eq8 eq6 -- superposition 6,8
  have eq57 (X0 X3 X4 X5 : G) : (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5)) := superpose eq6 eq45 -- forward demodulation 45,6
  have eq60 (X0 X3 X4 X5 X6 X7 : G) : (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ X3))) ◇ X6) = (X3 ◇ ((X4 ◇ (X0 ◇ X0)) ◇ (((X7 ◇ X7) ◇ X3) ◇ (X0 ◇ X0)))) := superpose eq6 eq36 -- forward demodulation 36,6
  have eq73 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X3 ◇ ((X4 ◇ (X0 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ X2))) ◇ (((X5 ◇ X5) ◇ X3) ◇ (X0 ◇ X0))))) = X4 := superpose eq8 eq44 -- superposition 44,8
  have eq74 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ X1) ◇ X0)))) = X0 := superpose eq6 eq44 -- superposition 44,6
  have eq90 (X0 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X3 ◇ ((X4 ◇ (X0 ◇ X0)) ◇ (((X5 ◇ X5) ◇ X3) ◇ (X0 ◇ X0))))) = X4 := superpose eq6 eq73 -- forward demodulation 73,6
  have eq125 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq6 eq9 -- superposition 9,6
  have eq155 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (X0 ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ X2)) := superpose eq125 eq6 -- superposition 6,125
  have eq156 (X0 X1 X2 : G) : (X1 ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = X2 := superpose eq125 eq6 -- superposition 6,125
  have eq164 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ X1))) := superpose eq125 eq44 -- superposition 44,125
  have eq329 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ X0))))) = X0 := superpose eq125 eq90 -- superposition 90,125
  have eq1098 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X0))) = (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) ◇ X3) := superpose eq156 eq8 -- superposition 8,156
  have eq1297 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = ((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ X2) := superpose eq14 eq44 -- superposition 44,14
  have eq1339 (X0 X3 : G) : (X3 ◇ X3) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) := superpose eq1098 eq1297 -- forward demodulation 1297,1098
  have eq1423 (X0 X3 : G) : (X3 ◇ X3) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq164 eq1339 -- forward demodulation 1339,164
  have eq1441 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq1423 eq1423 -- superposition 1423,1423
  have eq1556 (X0 X1 X2 X3 : G) : (X1 ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ ((X3 ◇ X3) ◇ X1)) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) = X2 := superpose eq1423 eq156 -- superposition 156,1423
  have eq1571 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq1423 eq11 -- superposition 11,1423
  have eq1574 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X1 ◇ X1)) ◇ X2))) = ((((X0 ◇ X0) ◇ X2) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) := superpose eq1423 eq14 -- superposition 14,1423
  have eq1601 (X0 X1 X2 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) := superpose eq1423 eq155 -- superposition 155,1423
  have eq1614 (X0 X1 X2 X3 X4 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ X0))) ◇ X4) = ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2))) := superpose eq1423 eq14 -- superposition 14,1423
  have eq1629 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))))) = X2 := superpose eq1423 eq329 -- superposition 329,1423
  have eq1670 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq1423 eq125 -- superposition 125,1423
  have eq1692 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0)))) = X2 := superpose eq1670 eq1629 -- forward demodulation 1629,1670
  have eq1701 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2))) = ((((X0 ◇ X0) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ X0))) ◇ X4) := superpose eq1670 eq1614 -- forward demodulation 1614,1670
  have eq1726 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ X2) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) = ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X2))) := superpose eq1670 eq1574 -- forward demodulation 1574,1670
  have eq1738 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ ((X3 ◇ X3) ◇ X1))) = X2 := superpose eq1571 eq1556 -- forward demodulation 1556,1571
  have eq1812 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq1571 eq1692 -- forward demodulation 1692,1571
  have eq1820 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2))) = ((((X0 ◇ X0) ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4) := superpose eq1571 eq1701 -- forward demodulation 1701,1571
  have eq1842 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X2) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X2))) := superpose eq1571 eq1726 -- forward demodulation 1726,1571
  have eq1848 (X0 X1 X2 X3 : G) : (X1 ◇ (((X0 ◇ X0) ◇ X2) ◇ ((X3 ◇ X3) ◇ X1))) = X2 := superpose eq1571 eq1738 -- forward demodulation 1738,1571
  have eq1906 (X0 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ X2) = ((((X0 ◇ X0) ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4) := superpose eq1812 eq1820 -- forward demodulation 1820,1812
  have eq1923 (X0 X2 X3 : G) : ((X3 ◇ X3) ◇ X2) = (((X0 ◇ X0) ◇ X2) ◇ (X0 ◇ X0)) := superpose eq1812 eq1842 -- forward demodulation 1842,1812
  have eq1962 (X0 X2 X3 : G) : ((X3 ◇ X3) ◇ X2) = ((X0 ◇ X0) ◇ X2) := superpose eq1571 eq1923 -- forward demodulation 1923,1571
  have eq2076 (X0 X1 X2 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (((X4 ◇ X4) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) = X2 := superpose eq57 eq44 -- superposition 44,57
  have eq2162 (X0 X1 X2 X4 : G) : ((X2 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (((X4 ◇ X4) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = X2 := superpose eq1812 eq2076 -- forward demodulation 2076,1812
  have eq2259 (X0 X1 X2 X4 : G) : ((X2 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X4 ◇ X4) ◇ X1)) = X2 := superpose eq1571 eq2162 -- forward demodulation 2162,1571
  have eq2341 (X1 X2 X4 : G) : ((X2 ◇ X1) ◇ ((X4 ◇ X4) ◇ X1)) = X2 := superpose eq1812 eq2259 -- forward demodulation 2259,1812
  have eq2688 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1441 eq7 -- superposition 7,1441
  have eq3226 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5)))) ◇ (((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X7 ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ X4)) ◇ X1))) = X7 := superpose eq60 eq44 -- superposition 44,60
  have eq3228 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) = ((X1 ◇ X1) ◇ (X1 ◇ ((((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5)))) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ X4)))) := superpose eq60 eq74 -- superposition 74,60
  have eq3314 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) = ((X1 ◇ X1) ◇ (X1 ◇ ((((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5)))) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4)))) := superpose eq1571 eq3228 -- forward demodulation 3228,1571
  have eq3316 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5)))) ◇ (((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X7 ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4)) ◇ X1))) = X7 := superpose eq1571 eq3226 -- forward demodulation 3226,1571
  have eq3580 (X0 X1 X2 X5 X6 : G) : ((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) = ((X1 ◇ X1) ◇ (X1 ◇ ((((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5)))) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X2)))) := superpose eq1906 eq3314 -- forward demodulation 3314,1906
  have eq3582 (X0 X1 X2 X5 X6 X7 : G) : ((((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5)))) ◇ (((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X7 ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X2)) ◇ X1))) = X7 := superpose eq1906 eq3316 -- forward demodulation 3316,1906
  have eq3832 (X0 X1 X2 X5 X6 : G) : ((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) = ((X1 ◇ X1) ◇ (X1 ◇ X2)) := superpose eq1812 eq3580 -- forward demodulation 3580,1812
  have eq3834 (X0 X1 X2 X5 X6 X7 : G) : ((((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5)))) ◇ (((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X7 ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X2)) ◇ X1))) = X7 := superpose eq1571 eq3582 -- forward demodulation 3582,1571
  have eq4067 (X0 X1 X2 X5 X6 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X2)) = ((X2 ◇ (X5 ◇ X5)) ◇ ((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq1571 eq3832 -- forward demodulation 3832,1571
  have eq4069 (X0 X1 X2 X5 X6 X7 : G) : ((((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5)))) ◇ (((X2 ◇ (X5 ◇ X5)) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X5 ◇ X5))) ◇ ((X7 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X1))) = X7 := superpose eq1601 eq3834 -- forward demodulation 3834,1601
  have eq4276 (X1 X2 X5 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X2)) = ((X2 ◇ (X5 ◇ X5)) ◇ X1) := superpose eq1812 eq4067 -- forward demodulation 4067,1812
  have eq4278 (X0 X1 X2 X5 X6 X7 : G) : ((((X2 ◇ (X5 ◇ X5)) ◇ ((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X2 ◇ (X5 ◇ X5)) ◇ ((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ (((X2 ◇ (X5 ◇ X5)) ◇ ((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X7 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X1))) = X7 := superpose eq1571 eq4069 -- forward demodulation 4069,1571
  have eq4452 (X1 X2 : G) : (X2 ◇ X1) = ((X1 ◇ X1) ◇ (X1 ◇ X2)) := superpose eq1571 eq4276 -- forward demodulation 4276,1571
  have eq4454 (X0 X1 X2 X5 X7 : G) : ((((X2 ◇ (X5 ◇ X5)) ◇ X1) ◇ ((X2 ◇ (X5 ◇ X5)) ◇ X1)) ◇ (((X2 ◇ (X5 ◇ X5)) ◇ X1) ◇ ((X7 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X1))) = X7 := superpose eq1812 eq4278 -- forward demodulation 4278,1812
  have eq4585 (X0 X1 X2 X5 X7 : G) : (((X7 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X1) ◇ ((X2 ◇ (X5 ◇ X5)) ◇ X1)) = X7 := superpose eq4452 eq4454 -- forward demodulation 4454,4452
  have eq4680 (X0 X1 X2 X7 : G) : (((X7 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X1) ◇ (X2 ◇ X1)) = X7 := superpose eq1571 eq4585 -- forward demodulation 4585,1571
  have eq15044 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1962 eq2688 -- superposition 2688,1962
  have eq21347 (X0 X1 X3 : G) : (X0 ◇ X1) = ((X0 ◇ X3) ◇ (X1 ◇ X3)) := superpose eq2341 eq4680 -- superposition 4680,2341
  have eq22414 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq21347 eq15044 -- superposition 15044,21347
  subsumption eq22414 eq1848

theorem Equation42323216_implies_Equation58095929 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation58095929 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation58130179_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation58130179 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (((X0 ◇ X0) ◇ X3) ◇ X1)) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X1)) ◇ ((((X4 ◇ X4) ◇ X0) ◇ (((X0 ◇ X0) ◇ X5) ◇ (X3 ◇ X3))) ◇ X5))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((X3 ◇ X3) ◇ X4))) ◇ X2) ◇ ((((X5 ◇ X5) ◇ X3) ◇ X0) ◇ X4)) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 : G) : (X0 ◇ X0) = (X1 ◇ ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))))) := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X1) = (((((X2 ◇ X2) ◇ X0) ◇ (((X0 ◇ X0) ◇ X3) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ X3) ◇ ((X1 ◇ X1) ◇ (X0 ◇ ((X4 ◇ X4) ◇ (X1 ◇ X1))))) := superpose eq6 eq11 -- superposition 11,6
  have eq14 (X0 X1 : G) : (X0 ◇ X0) = (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq6 eq11 -- superposition 11,6
  have eq19 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq14 eq6 -- superposition 6,14
  have eq30 (X0 X1 X2 : G) : (X0 ◇ X0) = (X0 ◇ ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X2))) := superpose eq14 eq9 -- superposition 9,14
  have eq37 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1)) ◇ ((((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) = X0 := superpose eq14 eq9 -- superposition 9,14
  have eq43 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ X4))) ◇ ((((X5 ◇ X5) ◇ X2) ◇ (((X2 ◇ X2) ◇ X6) ◇ (X0 ◇ X0))) ◇ X6)) ◇ ((((X7 ◇ X7) ◇ X3) ◇ X0) ◇ X4)) = X3 := superpose eq9 eq6 -- superposition 6,9
  have eq56 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0)) ◇ X3) ◇ ((((X5 ◇ X5) ◇ X0) ◇ X2) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))))) = X0 := superpose eq11 eq10 -- superposition 10,11
  have eq67 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3))) ◇ X2) ◇ ((X0 ◇ X0) ◇ X3)) := superpose eq14 eq10 -- superposition 10,14
  have eq69 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ X2) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ ((((X5 ◇ X5) ◇ X0) ◇ (((X0 ◇ X0) ◇ X6) ◇ (((X7 ◇ X7) ◇ X4) ◇ X2))) ◇ X6)))) ◇ X3) ◇ X0) = X4 := superpose eq6 eq10 -- superposition 10,6
  have eq97 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X1) = (X1 ◇ ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (((X0 ◇ X0) ◇ X4) ◇ (X1 ◇ X1))) ◇ X4)))) := superpose eq6 eq30 -- superposition 30,6
  have eq131 (X0 X1 X2 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X2) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq6 eq12 -- superposition 12,6
  have eq151 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X1) = (((((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (((X0 ◇ X0) ◇ X4) ◇ (X1 ◇ X1))) ◇ X4)) ◇ ((X1 ◇ X1) ◇ X1)) := superpose eq6 eq131 -- superposition 131,6
  have eq746 (X0 X1 X2 : G) : (((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0)) = X0 := superpose eq6 eq56 -- superposition 56,6
  have eq968 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X2 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ ((((X3 ◇ X3) ◇ X2) ◇ (((X2 ◇ X2) ◇ X4) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ X4)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq97 eq6 -- superposition 6,97
  have eq1037 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq151 eq968 -- forward demodulation 968,151
  have eq1041 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq1037 eq14 -- superposition 14,1037
  have eq1048 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ X2) ◇ (X0 ◇ X0)) := superpose eq1037 eq69 -- superposition 69,1037
  have eq1069 (X0 X1 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq1037 eq19 -- superposition 19,1037
  have eq1080 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq1037 eq14 -- superposition 14,1037
  have eq1235 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq1037 eq1080 -- forward demodulation 1080,1037
  have eq1237 (X0 X1 X2 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2) ◇ (X0 ◇ X0)) := superpose eq1069 eq1048 -- forward demodulation 1048,1069
  have eq1238 (X0 X1 X2 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2) ◇ (X0 ◇ X0)) := superpose eq1037 eq1237 -- forward demodulation 1237,1037
  have eq1328 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) = X0 := superpose eq1041 eq6 -- superposition 6,1041
  have eq1339 (X0 X1 X2 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X2) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq1041 eq12 -- superposition 12,1041
  have eq1350 (X0 X1 X2 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq1235 eq1339 -- forward demodulation 1339,1235
  have eq1376 (X0 X1 X2 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq1037 eq1350 -- forward demodulation 1350,1037
  have eq1378 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq1238 eq1376 -- forward demodulation 1376,1238
  have eq1491 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X5)))) ◇ X2) ◇ X4) := superpose eq1378 eq69 -- superposition 69,1378
  have eq1595 (X0 X1 X2 X4 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ X4)) ◇ X2) ◇ X4) := superpose eq6 eq1491 -- forward demodulation 1491,6
  have eq1655 (X0 X1 X2 X4 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X2) ◇ X4)) ◇ X2) ◇ X4) := superpose eq1378 eq1595 -- forward demodulation 1595,1378
  have eq1930 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3))) := superpose eq1328 eq9 -- superposition 9,1328
  have eq2033 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ ((((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ X3) ◇ (X0 ◇ X0))) ◇ X3))) := superpose eq1378 eq1930 -- forward demodulation 1930,1378
  have eq2076 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq6 eq2033 -- forward demodulation 2033,6
  have eq2966 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3))) := superpose eq2076 eq9 -- superposition 9,2076
  have eq3089 (X0 X1 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq6 eq2966 -- forward demodulation 2966,6
  have eq3134 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq1378 eq3089 -- forward demodulation 3089,1378
  have eq3183 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = (((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((((X4 ◇ X4) ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))))) ◇ X2) ◇ X0) := superpose eq3134 eq69 -- superposition 69,3134
  have eq3186 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3)) ◇ ((((X4 ◇ X4) ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) = X0 := superpose eq3134 eq43 -- superposition 43,3134
  have eq3189 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3))) := superpose eq3134 eq9 -- superposition 9,3134
  have eq3350 (X0 X1 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) := superpose eq6 eq3189 -- forward demodulation 3189,6
  have eq3353 (X0 X1 X4 : G) : ((X1 ◇ X1) ◇ ((((X4 ◇ X4) ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) = X0 := superpose eq6 eq3186 -- forward demodulation 3186,6
  have eq3356 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = (((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((((X4 ◇ X4) ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ X2) ◇ X0) := superpose eq1378 eq3183 -- forward demodulation 3183,1378
  have eq3403 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq1378 eq3350 -- forward demodulation 3350,1378
  have eq3405 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ X0)) ◇ X2) ◇ X0) := superpose eq3353 eq3356 -- forward demodulation 3356,3353
  have eq3423 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ X2) ◇ X0) := superpose eq1378 eq3405 -- forward demodulation 3405,1378
  have eq3432 (X0 X3 : G) : (X0 ◇ X0) = (X3 ◇ X3) := superpose eq1655 eq3423 -- forward demodulation 3423,1655
  have eq3596 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)))) = X3 := superpose eq3432 eq37 -- superposition 37,3432
  have eq3806 (X0 X1 : G) : (X1 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) = X1 := superpose eq3432 eq6 -- superposition 6,3432
  have eq3812 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X3 ◇ X3) ◇ X1) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2)) = X1 := superpose eq3432 eq10 -- superposition 10,3432
  have eq3815 (X0 X1 X2 X3 : G) : (X1 ◇ X1) = (((((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) ◇ X3) ◇ ((X1 ◇ X1) ◇ X3)) := superpose eq3432 eq67 -- superposition 67,3432
  have eq3859 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ (X1 ◇ X1)) = X1 := superpose eq3432 eq746 -- superposition 746,3432
  have eq3972 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X1 ◇ X1))) ◇ (X1 ◇ X1)) = X1 := superpose eq1378 eq3859 -- forward demodulation 3859,1378
  have eq3999 (X0 X1 X2 X3 : G) : (X1 ◇ X1) = ((((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X3) ◇ ((X1 ◇ X1) ◇ X3)) := superpose eq3403 eq3815 -- forward demodulation 3815,3403
  have eq4002 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((((X3 ◇ X3) ◇ X1) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2)) = X1 := superpose eq3403 eq3812 -- forward demodulation 3812,3403
  have eq4008 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq3403 eq3806 -- forward demodulation 3806,3403
  have eq4077 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X4 ◇ X4) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)))) = X3 := superpose eq3403 eq3596 -- forward demodulation 3596,3403
  have eq4158 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X1 ◇ X1))) ◇ (X1 ◇ X1)) = X1 := superpose eq3403 eq3972 -- forward demodulation 3972,3403
  have eq4174 (X1 X2 X3 : G) : (X1 ◇ X1) = (((X2 ◇ X2) ◇ X3) ◇ ((X1 ◇ X1) ◇ X3)) := superpose eq3403 eq3999 -- forward demodulation 3999,3403
  have eq4228 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X4 ◇ X4) ◇ (X3 ◇ X3)))) = X3 := superpose eq4008 eq4077 -- forward demodulation 4077,4008
  have eq4286 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X1 ◇ X1))) = X1 := superpose eq4008 eq4158 -- forward demodulation 4158,4008
  have eq4342 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X4 ◇ X4))) = X3 := superpose eq4008 eq4228 -- forward demodulation 4228,4008
  have eq4390 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X1)) = X1 := superpose eq4008 eq4286 -- forward demodulation 4286,4008
  have eq4435 (X0 X1 X2 X3 : G) : (X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1))) = X3 := superpose eq4008 eq4342 -- forward demodulation 4342,4008
  have eq4708 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ (((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X5) ◇ ((X4 ◇ X4) ◇ ((((X6 ◇ X6) ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1)))) ◇ X5) ◇ X0) = X4 := superpose eq4008 eq69 -- superposition 69,4008
  have eq4931 (X0 X2 X3 X4 X5 : G) : (((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ (((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X5) ◇ X0)) ◇ X5) ◇ X0) = X4 := superpose eq4002 eq4708 -- forward demodulation 4708,4002
  have eq5079 (X0 X2 X3 X4 X5 : G) : (((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ (((X3 ◇ X3) ◇ X5) ◇ X0)) ◇ X5) ◇ X0) = X4 := superpose eq4174 eq4931 -- forward demodulation 4931,4174
  have eq5166 (X0 X3 X4 X5 : G) : (((X4 ◇ (((X3 ◇ X3) ◇ X5) ◇ X0)) ◇ X5) ◇ X0) = X4 := superpose eq4390 eq5079 -- forward demodulation 5079,4390
  have eq5452 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X3 ◇ ((X1 ◇ X1) ◇ (X4 ◇ X4)))) ◇ ((((X5 ◇ X5) ◇ X3) ◇ (((X3 ◇ X3) ◇ X6) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ X6)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) = X1 := superpose eq3403 eq43 -- superposition 43,3403
  have eq5453 (X0 X1 X2 X3 X4 : G) : (((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X3) ◇ ((X1 ◇ X1) ◇ (X4 ◇ X4)))) ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) = X1 := superpose eq3403 eq10 -- superposition 10,3403
  have eq5570 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X3) ◇ ((X1 ◇ X1) ◇ (X4 ◇ X4)))) ◇ X3) = X1 := superpose eq4008 eq5453 -- forward demodulation 5453,4008
  have eq5571 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X3 ◇ ((X1 ◇ X1) ◇ (X4 ◇ X4)))) ◇ ((((X5 ◇ X5) ◇ X3) ◇ (((X3 ◇ X3) ◇ X6) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ X6)) = X1 := superpose eq4008 eq5452 -- forward demodulation 5452,4008
  have eq5690 (X0 X1 X2 X3 : G) : ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X3) ◇ (X1 ◇ X1))) ◇ X3) = X1 := superpose eq4008 eq5570 -- forward demodulation 5570,4008
  have eq5691 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X3 ◇ ((X1 ◇ X1) ◇ (X4 ◇ X4)))) ◇ ((((X5 ◇ X5) ◇ X3) ◇ ((X3 ◇ X3) ◇ X6)) ◇ X6)) = X1 := superpose eq4008 eq5571 -- forward demodulation 5571,4008
  have eq5777 (X0 X1 X2 X3 : G) : ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X3)) ◇ X3) = X1 := superpose eq4008 eq5690 -- forward demodulation 5690,4008
  have eq5778 (X0 X1 X2 X3 X5 X6 : G) : ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X3 ◇ (X1 ◇ X1))) ◇ ((((X5 ◇ X5) ◇ X3) ◇ ((X3 ◇ X3) ◇ X6)) ◇ X6)) = X1 := superpose eq4008 eq5691 -- forward demodulation 5691,4008
  have eq5837 (X0 X1 X2 X3 : G) : ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X0 ◇ X0) ◇ X3)) ◇ X3) = X1 := superpose eq4174 eq5777 -- forward demodulation 5777,4174
  have eq5838 (X0 X1 X2 X3 X5 X6 : G) : ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X3) ◇ ((((X5 ◇ X5) ◇ X3) ◇ ((X3 ◇ X3) ◇ X6)) ◇ X6)) = X1 := superpose eq4008 eq5778 -- forward demodulation 5778,4008
  have eq5870 (X0 X1 X3 : G) : ((X1 ◇ ((X0 ◇ X0) ◇ X3)) ◇ X3) = X1 := superpose eq4390 eq5837 -- forward demodulation 5837,4390
  have eq5871 (X1 X3 X5 X6 : G) : ((X1 ◇ X3) ◇ ((((X5 ◇ X5) ◇ X3) ◇ ((X3 ◇ X3) ◇ X6)) ◇ X6)) = X1 := superpose eq4390 eq5838 -- forward demodulation 5838,4390
  have eq5890 (X1 X3 X5 : G) : ((X1 ◇ X3) ◇ ((X5 ◇ X5) ◇ X3)) = X1 := superpose eq5870 eq5871 -- forward demodulation 5871,5870
  have eq6764 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X4 ◇ ((X3 ◇ X3) ◇ ((X5 ◇ X5) ◇ X0)))) ◇ ((((X6 ◇ X6) ◇ X4) ◇ (((X4 ◇ X4) ◇ X7) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)))) ◇ X7)) ◇ X0) = X3 := superpose eq4390 eq43 -- superposition 43,4390
  have eq6896 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X4 ◇ ((X3 ◇ X3) ◇ ((X5 ◇ X5) ◇ X0)))) ◇ ((((X6 ◇ X6) ◇ X4) ◇ ((X4 ◇ X4) ◇ X7)) ◇ X7)) ◇ X0) = X3 := superpose eq4008 eq6764 -- forward demodulation 6764,4008
  have eq7050 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X4 ◇ ((X3 ◇ X3) ◇ ((X5 ◇ X5) ◇ X0)))) ◇ ((X6 ◇ X6) ◇ X4)) ◇ X0) = X3 := superpose eq5870 eq6896 -- forward demodulation 6896,5870
  have eq7164 (X0 X1 X2 X3 X4 X6 : G) : (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X4 ◇ X0)) ◇ ((X6 ◇ X6) ◇ X4)) ◇ X0) = X3 := superpose eq4390 eq7050 -- forward demodulation 7050,4390
  have eq7232 (X0 X3 X4 X6 : G) : (((X3 ◇ (X4 ◇ X0)) ◇ ((X6 ◇ X6) ◇ X4)) ◇ X0) = X3 := superpose eq4390 eq7164 -- forward demodulation 7164,4390
  have eq7468 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X3 ◇ X1)) = (X1 ◇ ((X0 ◇ X0) ◇ ((((X4 ◇ X4) ◇ X3) ◇ (((X3 ◇ X3) ◇ X5) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X1))))) ◇ X5))) := superpose eq5870 eq9 -- superposition 9,5870
  have eq7570 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X3 ◇ X1)) = (X1 ◇ ((X0 ◇ X0) ◇ ((((X4 ◇ X4) ◇ X3) ◇ ((X3 ◇ X3) ◇ X5)) ◇ X5))) := superpose eq4008 eq7468 -- forward demodulation 7468,4008
  have eq7693 (X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X3 ◇ X1)) = (X1 ◇ X3) := superpose eq4002 eq7570 -- forward demodulation 7570,4002
  have eq11248 (X0 X1 X2 : G) : ((X2 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X2 := superpose eq7693 eq5890 -- superposition 5890,7693
  have eq20710 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ ((X2 ◇ X2) ◇ X3))) = ((X0 ◇ X3) ◇ X1) := superpose eq11248 eq5166 -- superposition 5166,11248
  have eq27318 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X3) = (X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X4 ◇ X4) ◇ X2))) := superpose eq5166 eq7232 -- superposition 7232,5166
  have eq27483 (X0 X1 X2 X3 : G) : (X0 ◇ X3) = ((X0 ◇ X2) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) := superpose eq20710 eq27318 -- forward demodulation 27318,20710
  have eq27687 (X0 X2 X3 : G) : (X0 ◇ X3) = ((X0 ◇ X2) ◇ (X3 ◇ X2)) := superpose eq7693 eq27483 -- forward demodulation 27483,7693
  have eq28344 : sK0 ≠ (sK1 ◇ (((sK1 ◇ sK1) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq27687 eq7 -- superposition 7,27687
  subsumption eq28344 eq4435

theorem Equation42323216_implies_Equation58130179 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation58130179 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation58130628_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation58130628 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (((X1 ◇ X1) ◇ X3) ◇ X1)) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ X0) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X4) ◇ (X2 ◇ X2))) ◇ X4) = (X1 ◇ ((X0 ◇ (((X1 ◇ X1) ◇ X5) ◇ X1)) ◇ X5)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X1)) ◇ ((((X4 ◇ X4) ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X5) ◇ (X1 ◇ X1))) ◇ X5))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X2)))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq18 (X0 X1 X2 X3 X4 X5 X6 : G) : (X5 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X5 ◇ X5) ◇ X6) ◇ X5)) ◇ X6)) = (((X0 ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ X2)) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4) ◇ (X3 ◇ X3))) ◇ X4) := superpose eq8 eq8 -- superposition 8,8
  have eq39 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X0 ◇ ((X1 ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ X2))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq49 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4) ◇ (X3 ◇ X3))) ◇ X4) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq52 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X1) = (((X0 ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ X2)) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4) ◇ (X3 ◇ X3))) ◇ X4) := superpose eq6 eq18 -- forward demodulation 18,6
  have eq64 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)) ◇ X4))) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq39 eq39 -- superposition 39,39
  have eq66 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X0) = ((X3 ◇ X3) ◇ X0) := superpose eq6 eq39 -- superposition 39,6
  have eq67 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ (X2 ◇ X2))) ◇ X3)) = X1 := superpose eq8 eq39 -- superposition 39,8
  have eq77 (X0 X1 X2 X3 X4 X5 X6 : G) : (X2 ◇ X0) = ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)) ◇ X4))) ◇ X2)) ◇ ((((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ X6) ◇ (X5 ◇ X5))) ◇ X6) := superpose eq39 eq8 -- superposition 8,39
  have eq78 (X0 X1 X2 X5 X6 : G) : (X2 ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X2)) ◇ ((((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ X6) ◇ (X5 ◇ X5))) ◇ X6) := superpose eq39 eq77 -- forward demodulation 77,39
  have eq80 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq39 eq64 -- forward demodulation 64,39
  have eq81 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X2 ◇ X2) ◇ (((((X3 ◇ X3) ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0))) = (X1 ◇ ((X0 ◇ (X4 ◇ X1)) ◇ ((((X5 ◇ X5) ◇ X4) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X6) ◇ (X1 ◇ X1))) ◇ X6))) := superpose eq10 eq9 -- superposition 9,10
  have eq93 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X2) = ((((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X0 ◇ ((((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ (((((((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((X1 ◇ X1) ◇ X0))) ◇ ((((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((X1 ◇ X1) ◇ X0)))) ◇ X4) ◇ ((((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((X1 ◇ X1) ◇ X0))))) ◇ X4))) := superpose eq10 eq9 -- superposition 9,10
  have eq104 (X0 X1 X2 X3 X4 X5 X6 : G) : (X3 ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X3)) ◇ (((X0 ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ X2)) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X6) ◇ (X3 ◇ X3))) ◇ X6))) = X5 := superpose eq8 eq9 -- superposition 9,8
  have eq115 (X0 X1 X2 : G) : ((((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ ((((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ ((((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X0 ◇ X0) ◇ X1)))) = X1 := superpose eq9 eq10 -- superposition 10,9
  have eq129 (X0 X1 X2 : G) : (((((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))))) = X1 := superpose eq80 eq115 -- forward demodulation 115,80
  have eq137 (X1 X3 X4 X5 : G) : (X3 ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X3)) ◇ (X1 ◇ X1))) = X5 := superpose eq52 eq104 -- forward demodulation 104,52
  have eq147 (X0 X1 X2 : G) : (X2 ◇ X2) = ((((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X0 ◇ (X2 ◇ X2))) := superpose eq49 eq93 -- forward demodulation 93,49
  have eq158 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X2 ◇ X2) ◇ (((((X3 ◇ X3) ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0))) = (X1 ◇ ((X0 ◇ (X4 ◇ X1)) ◇ ((((X5 ◇ X5) ◇ X4) ◇ (((X1 ◇ X1) ◇ X6) ◇ (X1 ◇ X1))) ◇ X6))) := superpose eq80 eq81 -- forward demodulation 81,80
  have eq165 (X0 X1 X2 : G) : (((((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) = X1 := superpose eq78 eq129 -- forward demodulation 129,78
  have eq173 (X1 X3 X4 X5 : G) : (X3 ◇ ((((X4 ◇ X4) ◇ X5) ◇ ((X1 ◇ X1) ◇ X3)) ◇ (X1 ◇ X1))) = X5 := superpose eq80 eq137 -- forward demodulation 137,80
  have eq180 (X0 X1 X2 : G) : (X2 ◇ X2) = ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X0 ◇ (X2 ◇ X2))) := superpose eq80 eq147 -- forward demodulation 147,80
  have eq188 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ ((X0 ◇ (X4 ◇ X1)) ◇ ((((X5 ◇ X5) ◇ X4) ◇ (((X1 ◇ X1) ◇ X6) ◇ (X1 ◇ X1))) ◇ X6))) = (((X3 ◇ X3) ◇ X0) ◇ ((((X3 ◇ X3) ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)) ◇ (X2 ◇ X2))) := superpose eq80 eq158 -- forward demodulation 158,80
  have eq194 (X0 X1 X2 : G) : (((((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ X2)) = X1 := superpose eq80 eq165 -- forward demodulation 165,80
  have eq205 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X2 ◇ X2))) := superpose eq80 eq180 -- forward demodulation 180,80
  have eq210 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ ((X0 ◇ (X4 ◇ X1)) ◇ ((((X5 ◇ X5) ◇ X4) ◇ (((X1 ◇ X1) ◇ X6) ◇ (X1 ◇ X1))) ◇ X6))) = (((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) := superpose eq80 eq188 -- forward demodulation 188,80
  have eq212 (X0 X1 X2 : G) : ((((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ X2)) = X1 := superpose eq80 eq194 -- forward demodulation 194,80
  have eq215 (X0 X1 X2 : G) : (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ X2)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ X2)) = X1 := superpose eq80 eq212 -- forward demodulation 212,80
  have eq216 (X0 X1 X2 : G) : ((((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ X2)) = X1 := superpose eq80 eq215 -- forward demodulation 215,80
  have eq217 (X0 X1 X2 : G) : (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ X2)) = X1 := superpose eq80 eq216 -- forward demodulation 216,80
  have eq218 (X0 X1 X2 : G) : ((X1 ◇ (X0 ◇ X0)) ◇ (X2 ◇ X2)) = X1 := superpose eq80 eq217 -- forward demodulation 217,80
  have eq220 (X0 X1 X2 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X2)) = X0 := superpose eq9 eq218 -- superposition 218,9
  have eq228 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X2) = (X1 ◇ ((X0 ◇ X0) ◇ ((((X3 ◇ X3) ◇ X1) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X4) ◇ (X1 ◇ X1))) ◇ X4))) := superpose eq218 eq9 -- superposition 9,218
  have eq243 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ (((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X5) ◇ (X1 ◇ X1))) ◇ X5))) = X3 := superpose eq218 eq9 -- superposition 9,218
  have eq268 (X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X5)) ◇ X5))) = X3 := superpose eq80 eq243 -- forward demodulation 243,80
  have eq283 (X1 X2 : G) : (X2 ◇ X2) = (X1 ◇ X1) := superpose eq67 eq228 -- forward demodulation 228,67
  have eq289 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X0)) = X0 := superpose eq218 eq220 -- forward demodulation 220,218
  have eq298 (X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ ((X5 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X5))) = X3 := superpose eq80 eq268 -- forward demodulation 268,80
  have eq312 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq80 eq289 -- forward demodulation 289,80
  have eq317 (X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ ((X5 ◇ (X1 ◇ X1)) ◇ X5))) = X3 := superpose eq80 eq298 -- forward demodulation 298,80
  have eq327 (X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ (X5 ◇ X5))) = X3 := superpose eq312 eq317 -- forward demodulation 317,312
  have eq332 (X1 X2 X3 X4 : G) : (X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X1))) = X3 := superpose eq312 eq327 -- forward demodulation 327,312
  have eq380 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ ((X3 ◇ (((X0 ◇ X0) ◇ X4) ◇ (X2 ◇ (X0 ◇ X0)))) ◇ X4))) = X3 := superpose eq205 eq39 -- superposition 39,205
  have eq386 (X0 X2 X3 X4 : G) : (((X3 ◇ (((X0 ◇ X0) ◇ X4) ◇ (X2 ◇ (X0 ◇ X0)))) ◇ X4) ◇ (X2 ◇ (X0 ◇ X0))) = X3 := superpose eq80 eq380 -- forward demodulation 380,80
  have eq418 (X0 X2 X3 X4 : G) : (((X3 ◇ (((X0 ◇ X0) ◇ X4) ◇ X2)) ◇ X4) ◇ X2) = X3 := superpose eq312 eq386 -- forward demodulation 386,312
  have eq547 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X2 ◇ X2)))) = X3 := superpose eq283 eq39 -- superposition 39,283
  have eq550 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq283 eq7 -- superposition 7,283
  have eq581 (X0 X2 X3 : G) : (((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X2 ◇ X2)) ◇ X2) = X3 := superpose eq80 eq547 -- forward demodulation 547,80
  have eq628 (X0 X2 X3 : G) : ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X2) = X3 := superpose eq312 eq581 -- forward demodulation 581,312
  have eq737 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ (X0 ◇ X2)) ◇ ((((X4 ◇ X4) ◇ X0) ◇ ((X5 ◇ X5) ◇ (X2 ◇ X2))) ◇ (X5 ◇ X5))))) = X3 := superpose eq173 eq39 -- superposition 39,173
  have eq744 (X0 X2 X3 X4 X5 : G) : (((X3 ◇ (X0 ◇ X2)) ◇ ((((X4 ◇ X4) ◇ X0) ◇ ((X5 ◇ X5) ◇ (X2 ◇ X2))) ◇ (X5 ◇ X5))) ◇ X2) = X3 := superpose eq80 eq737 -- forward demodulation 737,80
  have eq794 (X0 X2 X3 X4 X5 : G) : (((X3 ◇ (X0 ◇ X2)) ◇ (((X4 ◇ X4) ◇ X0) ◇ ((X5 ◇ X5) ◇ (X2 ◇ X2)))) ◇ X2) = X3 := superpose eq312 eq744 -- forward demodulation 744,312
  have eq837 (X0 X2 X3 X4 X5 : G) : (((X3 ◇ (X0 ◇ X2)) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ X5))) ◇ X2) = X3 := superpose eq312 eq794 -- forward demodulation 794,312
  have eq869 (X0 X2 X3 X4 : G) : (((X3 ◇ (X0 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X2) = X3 := superpose eq312 eq837 -- forward demodulation 837,312
  have eq1926 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq66 eq550 -- superposition 550,66
  have eq3552 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ ((X1 ◇ X0) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))))) = X3 := superpose eq80 eq39 -- superposition 39,80
  have eq3693 (X0 X1 X3 : G) : (((X3 ◇ (X0 ◇ X1)) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) ◇ (X1 ◇ X0)) = X3 := superpose eq80 eq3552 -- forward demodulation 3552,80
  have eq3759 (X0 X1 X3 : G) : ((X3 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X3 := superpose eq312 eq3693 -- forward demodulation 3693,312
  have eq15418 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ (X0 ◇ (X1 ◇ X2))) ◇ (X6 ◇ X6)) = (X1 ◇ (X0 ◇ ((((X3 ◇ X3) ◇ X2) ◇ (((X1 ◇ X1) ◇ X4) ◇ (X1 ◇ X1))) ◇ X4))) := superpose eq3759 eq210 -- superposition 210,3759
  have eq16521 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ (X0 ◇ (X1 ◇ X2))) ◇ (X6 ◇ X6)) = (X1 ◇ (X0 ◇ ((((X3 ◇ X3) ◇ X2) ◇ ((X1 ◇ X1) ◇ X4)) ◇ X4))) := superpose eq312 eq15418 -- forward demodulation 15418,312
  have eq17092 (X0 X1 X2 X3 X5 X6 : G) : (((X5 ◇ X5) ◇ (X0 ◇ (X1 ◇ X2))) ◇ (X6 ◇ X6)) = (X1 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X2))) := superpose eq628 eq16521 -- forward demodulation 16521,628
  have eq17637 (X0 X1 X2 X3 X5 : G) : ((X5 ◇ X5) ◇ (X0 ◇ (X1 ◇ X2))) = (X1 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X2))) := superpose eq312 eq17092 -- forward demodulation 17092,312
  have eq18084 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X2))) = ((X1 ◇ X2) ◇ X0) := superpose eq80 eq17637 -- forward demodulation 17637,80
  have eq26315 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X3) = (X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X4 ◇ X4) ◇ X2))) := superpose eq418 eq869 -- superposition 869,418
  have eq26490 (X0 X1 X2 X3 : G) : (X0 ◇ X3) = ((X0 ◇ X2) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) := superpose eq18084 eq26315 -- forward demodulation 26315,18084
  have eq26681 (X0 X2 X3 : G) : (X0 ◇ X3) = ((X0 ◇ X2) ◇ (X3 ◇ X2)) := superpose eq80 eq26490 -- forward demodulation 26490,80
  have eq28951 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq26681 eq1926 -- superposition 1926,26681
  subsumption eq28951 eq332

theorem Equation42323216_implies_Equation58130628 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation58130628 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation58131718_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation58131718 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (((X3 ◇ X3) ◇ X2) ◇ X1)) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ X0) ◇ (((X4 ◇ X4) ◇ X3) ◇ (X2 ◇ X2))) ◇ X3) = (X1 ◇ ((X0 ◇ (((X5 ◇ X5) ◇ X2) ◇ X1)) ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((X3 ◇ X3) ◇ X4))) ◇ X1) ◇ ((((X4 ◇ X4) ◇ X5) ◇ X0) ◇ X4)) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq25 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ ((((X4 ◇ X4) ◇ X0) ◇ X2) ◇ (((X4 ◇ X4) ◇ X0) ◇ X2)))) ◇ X1) = (X0 ◇ ((X0 ◇ X0) ◇ (((X4 ◇ X4) ◇ X0) ◇ X2))) := superpose eq6 eq8 -- superposition 8,6
  have eq31 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X0 ◇ ((X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X3))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq33 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ (((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X5) ◇ ((X0 ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ X0)) ◇ X1)) ◇ X3)) ◇ (X4 ◇ X4))) = X5 := superpose eq8 eq6 -- superposition 6,8
  have eq37 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ (((X6 ◇ X6) ◇ X3) ◇ (X5 ◇ X5))) ◇ X3) = (X4 ◇ ((((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3))) ◇ X0) ◇ (((X7 ◇ X7) ◇ X5) ◇ X4)) ◇ X5)) := superpose eq8 eq6 -- superposition 6,8
  have eq38 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X1 ◇ X1))) ◇ X0) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq67 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ X1)) ◇ X1) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4) ◇ X0) ◇ (X3 ◇ X3))) = X4 := superpose eq10 eq6 -- superposition 6,10
  have eq71 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ X4) ◇ X3)) ◇ X4)) = X5 := superpose eq10 eq6 -- superposition 6,10
  have eq74 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X6 ◇ ((X4 ◇ (((X7 ◇ X7) ◇ X5) ◇ X6)) ◇ X5)) = ((((X3 ◇ X3) ◇ X4) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ X3) ◇ (X5 ◇ X5))) ◇ X3) := superpose eq10 eq8 -- superposition 8,10
  have eq613 (X0 X1 X2 X3 : G) : (X0 ◇ (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X2 ◇ X2))) = X3 := superpose eq38 eq67 -- superposition 67,38
  have eq724 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ (X0 ◇ X0))) = X1 := superpose eq613 eq613 -- superposition 613,613
  have eq1046 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (X2 ◇ (((X0 ◇ X0) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)) ◇ X1)) := superpose eq724 eq8 -- superposition 8,724
  have eq1047 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1))) = X2 := superpose eq724 eq10 -- superposition 10,724
  have eq1048 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq724 eq6 -- superposition 6,724
  have eq1054 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq724 eq71 -- superposition 71,724
  have eq1065 (X0 X1 X2 X3 X4 X5 : G) : (X5 ◇ X5) = (((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0) ◇ (X2 ◇ X2))) ◇ (((X3 ◇ X3) ◇ X1) ◇ ((X4 ◇ X4) ◇ X5))) ◇ X1) ◇ (X0 ◇ X5)) := superpose eq724 eq10 -- superposition 10,724
  have eq1108 (X0 X1 X2 X3 X4 X5 : G) : (X4 ◇ X0) = ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (X3 ◇ X3))) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X1) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (X3 ◇ X3)) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (X3 ◇ X3))))) ◇ X1) := superpose eq724 eq8 -- superposition 8,724
  have eq1118 (X0 X1 X3 X4 X5 : G) : (X4 ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X4)) ◇ (((X5 ◇ X5) ◇ X1) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (X3 ◇ X3)) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (X3 ◇ X3))))) ◇ X1) := superpose eq724 eq1108 -- forward demodulation 1108,724
  have eq1130 (X0 X1 X3 X4 X5 : G) : (X5 ◇ X5) = (((X0 ◇ (((X3 ◇ X3) ◇ X1) ◇ ((X4 ◇ X4) ◇ X5))) ◇ X1) ◇ (X0 ◇ X5)) := superpose eq724 eq1065 -- forward demodulation 1065,724
  have eq1135 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq1054 eq1048 -- forward demodulation 1048,1054
  have eq1136 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (X0 ◇ X0))) = X2 := superpose eq1054 eq1047 -- forward demodulation 1047,1054
  have eq1155 (X0 X1 X4 X5 : G) : (X4 ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X4)) ◇ ((X5 ◇ X5) ◇ X1)) ◇ X1) := superpose eq1054 eq1118 -- forward demodulation 1118,1054
  have eq1168 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) = X2 := superpose eq1054 eq1136 -- forward demodulation 1136,1054
  have eq1195 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq1054 eq1168 -- forward demodulation 1168,1054
  have eq1262 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ ((((X0 ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5))) ◇ X5) ◇ (X0 ◇ X5)) ◇ X1)) ◇ (X2 ◇ X2))) = X3 := superpose eq31 eq33 -- superposition 33,31
  have eq1325 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2)) ◇ X3)) ◇ (X5 ◇ X5))) ◇ (X1 ◇ X1)) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2)) ◇ X3)) ◇ (X5 ◇ X5))) ◇ (X1 ◇ X1))) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ (X6 ◇ X6))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2)) ◇ X3)) ◇ (X5 ◇ X5))) ◇ (X1 ◇ X1))) = X7 := superpose eq33 eq38 -- superposition 38,33
  have eq1352 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2)) ◇ X3)) ◇ (X5 ◇ X5))) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2)) ◇ X3)) ◇ (X5 ◇ X5)))) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ (X6 ◇ X6))) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2)) ◇ X3)) ◇ (X5 ◇ X5)))) = X7 := superpose eq1054 eq1325 -- forward demodulation 1325,1054
  have eq1406 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ ((((X0 ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5))) ◇ X5) ◇ (X0 ◇ X5)) ◇ X1))) = X3 := superpose eq1054 eq1262 -- forward demodulation 1262,1054
  have eq1469 (X0 X1 X2 X3 X4 X6 X7 : G) : ((((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X2 ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2)) ◇ X3))) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X2 ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2)) ◇ X3)))) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ (X6 ◇ X6))) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X2 ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2)) ◇ X3)))) = X7 := superpose eq1054 eq1352 -- forward demodulation 1352,1054
  have eq1521 (X1 X2 X3 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ ((X5 ◇ X5) ◇ X1))) = X3 := superpose eq1130 eq1406 -- forward demodulation 1406,1130
  have eq1583 (X0 X1 X3 X6 X7 : G) : ((((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X3 ◇ X3)) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X3 ◇ X3))) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ (X6 ◇ X6))) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X3 ◇ X3))) = X7 := superpose eq1046 eq1469 -- forward demodulation 1469,1046
  have eq1633 (X1 X2 X3 X5 : G) : (X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X5 ◇ X5) ◇ X1))) = X3 := superpose eq1054 eq1521 -- forward demodulation 1521,1054
  have eq1685 (X0 X1 X6 X7 : G) : (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ (X6 ◇ X6))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) = X7 := superpose eq1054 eq1583 -- forward demodulation 1583,1054
  have eq1768 (X0 X1 X6 X7 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ (X6 ◇ X6))) ◇ ((X1 ◇ X1) ◇ X0)) = X7 := superpose eq1054 eq1685 -- forward demodulation 1685,1054
  have eq1826 (X0 X1 X6 X7 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X6 ◇ X6) ◇ X7)) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) = X7 := superpose eq1054 eq1768 -- forward demodulation 1768,1054
  have eq1859 (X0 X1 X7 : G) : ((X7 ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) = X7 := superpose eq1195 eq1826 -- forward demodulation 1826,1195
  have eq3240 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1135 eq7 -- superposition 7,1135
  have eq5939 (X0 X1 X2 : G) : (X0 ◇ X2) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ (X0 ◇ (X1 ◇ X1)))) := superpose eq1859 eq31 -- superposition 31,1859
  have eq6025 (X0 X1 X2 : G) : (X0 ◇ X2) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X0)) := superpose eq1054 eq5939 -- forward demodulation 5939,1054
  have eq6187 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq1054 eq6025 -- forward demodulation 6025,1054
  have eq6417 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X1 ◇ (X0 ◇ X3)) = ((((X6 ◇ X6) ◇ ((((((X2 ◇ X2) ◇ X3) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ ((X4 ◇ X4) ◇ X0)) ◇ (((X5 ◇ X5) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ (X4 ◇ X4)))) ◇ (((((X7 ◇ X7) ◇ X8) ◇ ((X9 ◇ X9) ◇ X8)) ◇ X6) ◇ (X3 ◇ X3))) ◇ X6) := superpose eq38 eq74 -- superposition 74,38
  have eq7137 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X1 ◇ (X0 ◇ X3)) = ((((X6 ◇ X6) ◇ ((((((X2 ◇ X2) ◇ X3) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ ((X4 ◇ X4) ◇ X0)) ◇ (((X5 ◇ X5) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ (X4 ◇ X4)))) ◇ ((((X7 ◇ X7) ◇ X8) ◇ ((X9 ◇ X9) ◇ X8)) ◇ X6)) ◇ X6) := superpose eq1054 eq6417 -- forward demodulation 6417,1054
  have eq7492 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X1 ◇ (X0 ◇ X3)) = ((((X6 ◇ X6) ◇ ((((((X2 ◇ X2) ◇ X3) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ ((X4 ◇ X4) ◇ X0)) ◇ (((X5 ◇ X5) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ (X4 ◇ X4)))) ◇ ((X7 ◇ X7) ◇ X6)) ◇ X6) := superpose eq1859 eq7137 -- forward demodulation 7137,1859
  have eq7837 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (X0 ◇ X3)) = ((((X5 ◇ X5) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ (X4 ◇ X4)) ◇ (((((X2 ◇ X2) ◇ X3) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ ((X4 ◇ X4) ◇ X0))) := superpose eq1155 eq7492 -- forward demodulation 7492,1155
  have eq8138 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (X0 ◇ X3)) = ((((X5 ◇ X5) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ (X4 ◇ X4)) ◇ (X0 ◇ (X4 ◇ X4))) := superpose eq6187 eq7837 -- forward demodulation 7837,6187
  have eq8379 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (X0 ◇ X3)) = ((((X5 ◇ X5) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ (X4 ◇ X4)) ◇ X0) := superpose eq1054 eq8138 -- forward demodulation 8138,1054
  have eq8542 (X0 X1 X2 X3 X5 : G) : (X1 ◇ (X0 ◇ X3)) = (((X5 ◇ X5) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ X0) := superpose eq1054 eq8379 -- forward demodulation 8379,1054
  have eq8626 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ X3)) = ((X1 ◇ ((X2 ◇ X2) ◇ X3)) ◇ X0) := superpose eq6187 eq8542 -- forward demodulation 8542,6187
  have eq10360 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ X2))) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4) ◇ X2) ◇ (X3 ◇ X3))) = X4 := superpose eq25 eq67 -- superposition 67,25
  have eq10511 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4) ◇ X2) ◇ (X3 ◇ X3)) ◇ (((X1 ◇ X1) ◇ X0) ◇ X2))) = X4 := superpose eq8626 eq10360 -- forward demodulation 10360,8626
  have eq10521 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4) ◇ X2) ◇ (((X1 ◇ X1) ◇ X0) ◇ X2))) = X4 := superpose eq1054 eq10511 -- forward demodulation 10511,1054
  have eq10529 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((((X3 ◇ X3) ◇ X4) ◇ X2) ◇ (((X1 ◇ X1) ◇ X0) ◇ X2))) = X4 := superpose eq1054 eq10521 -- forward demodulation 10521,1054
  have eq10693 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X0) = (X2 ◇ (((X0 ◇ X1) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2)) ◇ X3)) := superpose eq6187 eq6 -- superposition 6,6187
  have eq12201 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((((X2 ◇ X2) ◇ sK1) ◇ (X3 ◇ X3)) ◇ (((X2 ◇ X2) ◇ sK1) ◇ (X3 ◇ X3))) ◇ sK0) ◇ sK2) ◇ ((X0 ◇ ((((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ sK1) ◇ (X3 ◇ X3))) ◇ (((X4 ◇ X4) ◇ X1) ◇ (sK1 ◇ sK1))) ◇ X1) ◇ (((X5 ◇ X5) ◇ X3) ◇ X0)) ◇ X3)) ◇ sK2))) := superpose eq37 eq3240 -- superposition 3240,37
  have eq12320 (X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((((X2 ◇ X2) ◇ sK1) ◇ (X3 ◇ X3)) ◇ (((X2 ◇ X2) ◇ sK1) ◇ (X3 ◇ X3))) ◇ sK0) ◇ sK2) ◇ ((X1 ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ sK1) ◇ (X3 ◇ X3))) ◇ (((X4 ◇ X4) ◇ X1) ◇ (sK1 ◇ sK1)))) ◇ sK2))) := superpose eq10693 eq12201 -- forward demodulation 12201,10693
  have eq12340 (X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((((X2 ◇ X2) ◇ sK1) ◇ (X3 ◇ X3)) ◇ (((X2 ◇ X2) ◇ sK1) ◇ (X3 ◇ X3))) ◇ sK0) ◇ sK2) ◇ ((X1 ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ sK1) ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X4) ◇ X1))) ◇ sK2))) := superpose eq1054 eq12320 -- forward demodulation 12320,1054
  have eq12358 (X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((X2 ◇ X2) ◇ sK1) ◇ (X3 ◇ X3)) ◇ (((X2 ◇ X2) ◇ sK1) ◇ (X3 ◇ X3))) ◇ sK0) ◇ sK2) ◇ ((((X2 ◇ X2) ◇ sK1) ◇ (X3 ◇ X3)) ◇ sK2))) := superpose eq1633 eq12340 -- forward demodulation 12340,1633
  have eq12374 (X2 : G) : sK0 ≠ (sK1 ◇ ((((((X2 ◇ X2) ◇ sK1) ◇ ((X2 ◇ X2) ◇ sK1)) ◇ sK0) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq1054 eq12358 -- forward demodulation 12358,1054
  subsumption eq12374 eq10529

theorem Equation42323216_implies_Equation58131718 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation58131718 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation58131745_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation58131745 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (((X3 ◇ X3) ◇ X3) ◇ X1)) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ X0) ◇ (((X4 ◇ X4) ◇ X4) ◇ (X2 ◇ X2))) ◇ X4) = (X1 ◇ ((X0 ◇ (((X5 ◇ X5) ◇ X5) ◇ X1)) ◇ X5)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X3 ◇ X3) ◇ X3))) ◇ X2) ◇ ((((X4 ◇ X4) ◇ X5) ◇ X0) ◇ X3)) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq30 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X0 ◇ ((X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ X0)) ◇ X2))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq35 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X3) ◇ (X4 ◇ X4))) ◇ X3) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq47 (X0 X1 X2 X3 X4 : G) : ((((X3 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X4) ◇ X3)) ◇ X4)) ◇ (X3 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X4) ◇ X3)) ◇ X4))) ◇ (X3 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X4) ◇ X3)) ◇ X4))) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq30 eq30 -- superposition 30,30
  have eq49 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X0) = ((X3 ◇ X3) ◇ X0) := superpose eq6 eq30 -- superposition 30,6
  have eq58 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ ((((X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X3) ◇ X2)) ◇ X3)) ◇ (X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X3) ◇ X2)) ◇ X3))) ◇ (X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X3) ◇ X2)) ◇ X3))) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X5) ◇ (X6 ◇ X6))) ◇ X5) = (X4 ◇ X0) := superpose eq30 eq8 -- superposition 8,30
  have eq60 (X0 X1 X4 X5 X6 : G) : (X4 ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X4)) ◇ (((X5 ◇ X5) ◇ X5) ◇ (X6 ◇ X6))) ◇ X5) := superpose eq30 eq58 -- forward demodulation 58,30
  have eq62 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq30 eq47 -- forward demodulation 47,30
  have eq94 (X0 X1 X2 X3 X4 : G) : ((((((((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4)) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4)) ◇ X1) ◇ (((((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4)) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4)) ◇ X1)) ◇ (((((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4)) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4)) ◇ X1)) ◇ ((X4 ◇ X4) ◇ X4)) = (X1 ◇ X0) := superpose eq9 eq6 -- superposition 6,9
  have eq99 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X4 ◇ X4) ◇ X4))) ◇ X3)) ◇ (((X5 ◇ X5) ◇ X5) ◇ (X6 ◇ X6))) ◇ X5) = (X4 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq9 eq8 -- superposition 8,9
  have eq114 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X4 ◇ X4) ◇ X4))) ◇ X3)) ◇ (((X5 ◇ X5) ◇ X5) ◇ (X6 ◇ X6))) ◇ X5) = (X4 ◇ (X0 ◇ X0)) := superpose eq62 eq99 -- forward demodulation 99,62
  have eq119 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X0) = ((X1 ◇ ((((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4)) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4))) ◇ ((X4 ◇ X4) ◇ X4)) := superpose eq62 eq94 -- forward demodulation 94,62
  have eq144 (X0 X2 X3 X4 : G) : (X4 ◇ (X0 ◇ X0)) = (X3 ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X4 ◇ X4) ◇ X4)))) := superpose eq60 eq114 -- forward demodulation 114,60
  have eq149 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X0) = ((X1 ◇ (X4 ◇ (((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2)))) ◇ ((X4 ◇ X4) ◇ X4)) := superpose eq62 eq119 -- forward demodulation 119,62
  have eq167 (X0 X3 X4 : G) : (X4 ◇ (X0 ◇ X0)) = (X3 ◇ ((X0 ◇ X0) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X4 ◇ X4) ◇ X4)))) := superpose eq62 eq144 -- forward demodulation 144,62
  have eq180 (X0 X3 X4 : G) : (X4 ◇ (X0 ◇ X0)) = (X3 ◇ (((X4 ◇ X4) ◇ X4) ◇ ((X3 ◇ X3) ◇ X3))) := superpose eq62 eq167 -- forward demodulation 167,62
  have eq243 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq49 eq7 -- superposition 7,49
  have eq405 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ X1)) = ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X0) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)))) := superpose eq180 eq49 -- superposition 49,180
  have eq410 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ X0))) = X3 := superpose eq180 eq30 -- superposition 30,180
  have eq416 (X0 X1 X3 : G) : (((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ ((X3 ◇ X3) ◇ X3)) = X3 := superpose eq62 eq410 -- forward demodulation 410,62
  have eq421 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ X1)) = ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq62 eq405 -- forward demodulation 405,62
  have eq458 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq416 eq421 -- forward demodulation 421,416
  have eq503 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq49 eq243 -- superposition 243,49
  have eq695 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X1 ◇ X2) = ((X1 ◇ X0) ◇ (((((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X0)) ◇ ((((((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6)) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (X7 ◇ X7))) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X0)) ◇ ((((((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6)) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (X7 ◇ X7)))) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X0)) ◇ ((((((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6)) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (X7 ◇ X7))))) := superpose eq35 eq149 -- superposition 149,35
  have eq696 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ X2) = (X0 ◇ (((((X3 ◇ X3) ◇ X0) ◇ ((((((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5)) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5))) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5))) ◇ X1)) ◇ (((X3 ◇ X3) ◇ X0) ◇ ((((((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5)) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5))) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5))) ◇ X1))) ◇ (((X3 ◇ X3) ◇ X0) ◇ ((((((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5)) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5))) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5))) ◇ X1)))) := superpose eq6 eq149 -- superposition 149,6
  have eq767 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ X2) = (X0 ◇ (((((((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5)) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5))) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X5 ◇ X5))) ◇ X1) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq62 eq696 -- forward demodulation 696,62
  have eq768 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X1 ◇ X2) = ((X1 ◇ X0) ◇ (((((((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6)) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (X7 ◇ X7)) ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X0)))) := superpose eq62 eq695 -- forward demodulation 695,62
  have eq823 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ X2) = (X0 ◇ ((((X5 ◇ X5) ◇ ((X4 ◇ X4) ◇ X2)) ◇ X1) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq62 eq767 -- forward demodulation 767,62
  have eq824 (X0 X1 X2 X4 X5 X6 X7 : G) : (X1 ◇ X2) = ((X1 ◇ X0) ◇ (((((((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6)) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (X7 ◇ X7)) ◇ (X0 ◇ (X4 ◇ X4)))) := superpose eq62 eq768 -- forward demodulation 768,62
  have eq871 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = (X0 ◇ (((X2 ◇ (X4 ◇ X4)) ◇ X1) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq62 eq823 -- forward demodulation 823,62
  have eq872 (X0 X1 X2 X5 X6 X7 : G) : (X1 ◇ X2) = ((X1 ◇ X0) ◇ (((((((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6)) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (X7 ◇ X7)) ◇ X0)) := superpose eq458 eq824 -- forward demodulation 824,458
  have eq905 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = (X0 ◇ ((X2 ◇ X1) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq458 eq871 -- forward demodulation 871,458
  have eq906 (X0 X1 X2 X5 X6 : G) : (X1 ◇ X2) = ((X1 ◇ X0) ◇ ((((((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6)) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ X0)) := superpose eq458 eq872 -- forward demodulation 872,458
  have eq929 (X0 X1 X2 X5 X6 : G) : (X1 ◇ X2) = ((X1 ◇ X0) ◇ (((X6 ◇ X6) ◇ ((X5 ◇ X5) ◇ X2)) ◇ X0)) := superpose eq62 eq906 -- forward demodulation 906,62
  have eq939 (X0 X1 X2 X5 : G) : (X1 ◇ X2) = ((X1 ◇ X0) ◇ ((X2 ◇ (X5 ◇ X5)) ◇ X0)) := superpose eq62 eq929 -- forward demodulation 929,62
  have eq942 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X1 ◇ X0) ◇ (X2 ◇ X0)) := superpose eq458 eq939 -- forward demodulation 939,458
  have eq949 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq49 eq503 -- superposition 503,49
  have eq953 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK1))) := superpose eq942 eq949 -- forward demodulation 949,942
  have eq957 (X0 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq458 eq953 -- forward demodulation 953,458
  have eq961 (X2 : G) : sK0 ≠ (sK0 ◇ (X2 ◇ X2)) := superpose eq905 eq957 -- forward demodulation 957,905
  subsumption eq961 eq458

theorem Equation42323216_implies_Equation58131745 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation58131745 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation58131773_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation58131773 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (((X3 ◇ X3) ◇ X4) ◇ X1)) ◇ X4)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X3 ◇ X3) ◇ X0) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X2 ◇ X2))) ◇ X5) = (X1 ◇ ((X0 ◇ (((X6 ◇ X6) ◇ X7) ◇ X1)) ◇ X7)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X1)) ◇ ((((X5 ◇ X5) ◇ X0) ◇ (((X6 ◇ X6) ◇ X7) ◇ (X4 ◇ X4))) ◇ X7))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X5))) ◇ X3) ◇ ((((X6 ◇ X6) ◇ X7) ◇ X0) ◇ X5)) = X7 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((X0 ◇ X0) ◇ (((X4 ◇ X4) ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq19 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X0) = ((X3 ◇ X3) ◇ X0) := superpose eq11 eq11 -- superposition 11,11
  have eq56 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ (X0 ◇ ((X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X3))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq128 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq19 eq7 -- superposition 7,19
  have eq132 (X0 X1 X2 : G) : (X2 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) = X2 := superpose eq19 eq6 -- superposition 6,19
  have eq217 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq6 eq9 -- superposition 9,6
  have eq241 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X3 ◇ X3)) = X2 := superpose eq9 eq11 -- superposition 11,9
  have eq368 (X0 X1 X2 X3 X5 X6 : G) : (((((X1 ◇ X1) ◇ X2) ◇ X0) ◇ (X3 ◇ X3)) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X2) ◇ X0)) = X6 := superpose eq10 eq10 -- superposition 10,10
  have eq377 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X0 ◇ X0) ◇ ((X3 ◇ X3) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X2) ◇ (X4 ◇ X4))) = X6 := superpose eq9 eq10 -- superposition 10,9
  have eq418 (X0 X1 X2 X3 X4 : G) : (((X3 ◇ X3) ◇ (X0 ◇ X1)) ◇ ((X4 ◇ X4) ◇ (X2 ◇ X2))) = (X1 ◇ X0) := superpose eq10 eq9 -- superposition 9,10
  have eq419 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq10 eq11 -- superposition 11,10
  have eq443 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq10 eq128 -- superposition 128,10
  have eq460 (X0 X1 X3 : G) : ((X3 ◇ X3) ◇ (X0 ◇ X1)) = (X1 ◇ X0) := superpose eq132 eq418 -- forward demodulation 418,132
  have eq489 (X0 X1 X2 X3 X5 X6 : G) : (((X0 ◇ X0) ◇ ((X3 ◇ X3) ◇ ((X1 ◇ X1) ◇ X2))) ◇ (((X5 ◇ X5) ◇ X6) ◇ X2)) = X6 := superpose eq217 eq377 -- forward demodulation 377,217
  have eq498 (X0 X1 X2 X5 X6 : G) : ((((X1 ◇ X1) ◇ X2) ◇ X0) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X2) ◇ X0)) = X6 := superpose eq217 eq368 -- forward demodulation 368,217
  have eq542 (X1 X2 X5 X6 : G) : (((X1 ◇ X1) ◇ X2) ◇ (((X5 ◇ X5) ◇ X6) ◇ X2)) = X6 := superpose eq419 eq489 -- forward demodulation 489,419
  have eq750 (X0 X2 X3 X4 X5 X6 X7 X8 : G) : (X6 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (((X7 ◇ X7) ◇ X8) ◇ X6)) ◇ X8)) = ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X5))) ◇ X4) := superpose eq419 eq8 -- superposition 8,419
  have eq809 (X0 X2 X3 X4 X6 X7 X8 : G) : (X6 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (((X7 ◇ X7) ◇ X8) ◇ X6)) ◇ X8)) = ((X0 ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4) := superpose eq217 eq750 -- forward demodulation 750,217
  have eq841 (X0 X3 X4 : G) : ((X0 ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4) = X0 := superpose eq6 eq809 -- forward demodulation 809,6
  have eq873 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : sK0 ≠ (sK1 ◇ ((((((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ X4))) ◇ X3) ◇ ((X8 ◇ X8) ◇ ((X1 ◇ (((X6 ◇ X6) ◇ X7) ◇ (X5 ◇ X5))) ◇ X7))) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq8 eq443 -- superposition 443,8
  have eq921 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ X4))) ◇ X3) ◇ (X7 ◇ (X1 ◇ (((X6 ◇ X6) ◇ X7) ◇ (X5 ◇ X5))))) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq460 eq873 -- forward demodulation 873,460
  have eq933 (X0 X1 X2 X3 X4 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ X4))) ◇ X3) ◇ (X7 ◇ (X1 ◇ ((X6 ◇ X6) ◇ X7)))) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq217 eq921 -- forward demodulation 921,217
  have eq937 (X0 X1 X2 X3 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3) ◇ (X7 ◇ (X1 ◇ ((X6 ◇ X6) ◇ X7)))) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq217 eq933 -- forward demodulation 933,217
  have eq939 (X0 X1 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (X1 ◇ ((X6 ◇ X6) ◇ X7)))) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq841 eq937 -- forward demodulation 937,841
  have eq3347 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq419 eq939 -- superposition 939,419
  have eq4949 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X3))) = X0 := superpose eq217 eq56 -- superposition 56,217
  have eq5147 (X0 X2 X3 : G) : ((X0 ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) = X0 := superpose eq460 eq4949 -- forward demodulation 4949,460
  have eq8575 (X0 X2 X3 X4 X5 : G) : (X0 ◇ ((((X4 ◇ X4) ◇ X5) ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) = X5 := superpose eq542 eq498 -- superposition 498,542
  have eq15259 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ ((sK0 ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ X2)) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq8 eq3347 -- superposition 3347,8
  have eq16591 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ ((sK0 ◇ X0) ◇ ((X3 ◇ X3) ◇ X0))) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq241 eq15259 -- superposition 15259,241
  have eq16666 (X0 X3 : G) : sK0 ≠ ((sK0 ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)) := superpose eq8575 eq16591 -- forward demodulation 16591,8575
  subsumption eq16666 eq5147

theorem Equation42323216_implies_Equation58131773 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation58131773 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation67953907_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation67953907 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ (((X5 ◇ X5) ◇ X1) ◇ (X2 ◇ ((X0 ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ X3))))))) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2))) ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)))) ◇ ((X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2))) ◇ ((X4 ◇ X5) ◇ (X0 ◇ X5)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X1 ◇ X1) = (((X2 ◇ ((X0 ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ X3))) ◇ (X2 ◇ ((X0 ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ X3)))) ◇ ((X2 ◇ ((X0 ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ X3))) ◇ (X5 ◇ (X0 ◇ (X1 ◇ ((X5 ◇ X6) ◇ (((X7 ◇ X7) ◇ X1) ◇ X6))))))) := superpose eq6 eq8 -- superposition 8,6
  have eq15 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2))) ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)))) = ((X4 ◇ X4) ◇ (X4 ◇ (X5 ◇ (((X6 ◇ X6) ◇ X4) ◇ ((X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2))) ◇ ((X5 ◇ X7) ◇ (X0 ◇ X7))))))) := superpose eq6 eq8 -- superposition 8,6
  have eq19 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq6 eq8 -- superposition 8,6
  have eq22 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X1) ◇ (X0 ◇ ((X2 ◇ X4) ◇ (((X5 ◇ X5) ◇ X0) ◇ X4)))))) ◇ (X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X1) ◇ (X0 ◇ ((X2 ◇ X4) ◇ (((X5 ◇ X5) ◇ X0) ◇ X4))))))) ◇ ((X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X1) ◇ (X0 ◇ ((X2 ◇ X4) ◇ (((X5 ◇ X5) ◇ X0) ◇ X4)))))) ◇ ((X6 ◇ X7) ◇ ((X0 ◇ X0) ◇ X7)))) = X6 := superpose eq8 eq6 -- superposition 6,8
  have eq23 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ X0) ◇ (((X7 ◇ X7) ◇ X1) ◇ (X2 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X2) ◇ (X0 ◇ ((X3 ◇ X5) ◇ (((X6 ◇ X6) ◇ X0) ◇ X5)))))))))) := superpose eq8 eq6 -- superposition 6,8
  have eq47 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq19 eq6 -- superposition 6,19
  have eq157 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X3 ◇ X3) ◇ X1) ◇ (X0 ◇ X0))))) := superpose eq47 eq6 -- superposition 6,47
  have eq158 (X0 X2 : G) : (X0 ◇ X0) = (X2 ◇ X2) := superpose eq6 eq157 -- forward demodulation 157,6
  have eq339 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq158 eq7 -- superposition 7,158
  have eq340 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X3) ◇ (((X4 ◇ X4) ◇ X1) ◇ X3)))) = X2 := superpose eq158 eq6 -- superposition 6,158
  have eq351 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X1 ◇ (X5 ◇ (((X6 ◇ X6) ◇ X1) ◇ (X3 ◇ ((X5 ◇ X7) ◇ (((X8 ◇ X8) ◇ X3) ◇ X7)))))))))) := superpose eq158 eq23 -- superposition 23,158
  have eq357 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ X0) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)))) = X2 := superpose eq158 eq6 -- superposition 6,158
  have eq360 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ ((X2 ◇ X3) ◇ (((X4 ◇ X4) ◇ X1) ◇ X3))) ◇ (X1 ◇ ((X2 ◇ X3) ◇ (((X4 ◇ X4) ◇ X1) ◇ X3)))) ◇ ((X1 ◇ ((X2 ◇ X3) ◇ (((X4 ◇ X4) ◇ X1) ◇ X3))) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X5)))) = X5 := superpose eq158 eq9 -- superposition 9,158
  have eq365 (X1 X3 X5 X6 X7 X8 : G) : (X1 ◇ X1) = (X1 ◇ (X5 ◇ (((X6 ◇ X6) ◇ X1) ◇ (X3 ◇ ((X5 ◇ X7) ◇ (((X8 ◇ X8) ◇ X3) ◇ X7)))))) := superpose eq357 eq351 -- forward demodulation 351,357
  have eq478 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq47 eq339 -- superposition 339,47
  have eq617 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ sK1) ◇ sK2))) := superpose eq47 eq478 -- superposition 478,47
  have eq809 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ sK0) ◇ sK2) ◇ ((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ sK1) ◇ sK2))) := superpose eq47 eq617 -- superposition 617,47
  have eq922 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ (X4 ◇ X4)) ◇ sK0) ◇ sK2) ◇ (((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ (X4 ◇ X4)) ◇ sK1) ◇ sK2))) := superpose eq47 eq809 -- superposition 809,47
  have eq1577 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ (X4 ◇ X4)) ◇ (X5 ◇ X5)) ◇ sK0) ◇ sK2) ◇ ((((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ (X4 ◇ X4)) ◇ (X5 ◇ X5)) ◇ sK1) ◇ sK2))) := superpose eq47 eq922 -- superposition 922,47
  have eq3874 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : (X1 ◇ X1) = (((X2 ◇ ((X3 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X4))) ◇ (X2 ◇ ((X3 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X4)))) ◇ ((X2 ◇ ((X3 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X4))) ◇ (((X6 ◇ ((X7 ◇ X8) ◇ (((X9 ◇ X9) ◇ X6) ◇ X8))) ◇ (X6 ◇ ((X7 ◇ X8) ◇ (((X9 ◇ X9) ◇ X6) ◇ X8)))) ◇ (X3 ◇ (X1 ◇ (X0 ◇ (((X11 ◇ X11) ◇ X1) ◇ ((X6 ◇ ((X7 ◇ X8) ◇ (((X9 ◇ X9) ◇ X6) ◇ X8))) ◇ ((X0 ◇ X10) ◇ (X7 ◇ X10)))))))))) := superpose eq9 eq11 -- superposition 11,9
  have eq4056 (X0 X1 X6 X7 X8 X9 X10 X11 : G) : (X1 ◇ X1) = (X1 ◇ (X0 ◇ (((X11 ◇ X11) ◇ X1) ◇ ((X6 ◇ ((X7 ◇ X8) ◇ (((X9 ◇ X9) ◇ X6) ◇ X8))) ◇ ((X0 ◇ X10) ◇ (X7 ◇ X10)))))) := superpose eq360 eq3874 -- forward demodulation 3874,360
  have eq5224 (X0 X1 X2 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ (((((((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X4 ◇ X4)) ◇ (X5 ◇ X5)) ◇ (X6 ◇ X6)) ◇ sK0) ◇ sK2) ◇ ((((((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X4 ◇ X4)) ◇ (X5 ◇ X5)) ◇ (X6 ◇ X6)) ◇ sK1) ◇ sK2))) := superpose eq47 eq1577 -- superposition 1577,47
  have eq11418 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 : G) : (X3 ◇ ((X4 ◇ X5) ◇ (((X6 ◇ X6) ◇ X3) ◇ X5))) = (((X8 ◇ (X9 ◇ (((X10 ◇ X10) ◇ X8) ◇ (X11 ◇ ((X9 ◇ X12) ◇ (((X13 ◇ X13) ◇ X11) ◇ X12)))))) ◇ (X8 ◇ (X9 ◇ (((X10 ◇ X10) ◇ X8) ◇ (X11 ◇ ((X9 ◇ X12) ◇ (((X13 ◇ X13) ◇ X11) ◇ X12))))))) ◇ ((X8 ◇ (X9 ◇ (((X10 ◇ X10) ◇ X8) ◇ (X11 ◇ ((X9 ◇ X12) ◇ (((X13 ◇ X13) ◇ X11) ◇ X12)))))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ ((X4 ◇ X5) ◇ (((X6 ◇ X6) ◇ X3) ◇ X5))) ◇ ((X1 ◇ X7) ◇ (X4 ◇ X7))))))) ◇ ((X11 ◇ X11) ◇ (X3 ◇ ((X4 ◇ X5) ◇ (((X6 ◇ X6) ◇ X3) ◇ X5))))))) := superpose eq15 eq22 -- superposition 22,15
  have eq11422 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X1) ◇ (X4 ◇ ((X2 ◇ X5) ◇ (((X6 ◇ X6) ◇ X4) ◇ X5)))))) ◇ (X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X1) ◇ (X4 ◇ ((X2 ◇ X5) ◇ (((X6 ◇ X6) ◇ X4) ◇ X5))))))) ◇ ((X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X1) ◇ (X4 ◇ ((X2 ◇ X5) ◇ (((X6 ◇ X6) ◇ X4) ◇ X5)))))) ◇ ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ X7)))) = X7 := superpose eq158 eq22 -- superposition 22,158
  have eq11668 (X0 X1 X4 X7 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ X7)))) = X7 := superpose eq365 eq11422 -- forward demodulation 11422,365
  have eq11672 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 : G) : (X3 ◇ ((X4 ◇ X5) ◇ (((X6 ◇ X6) ◇ X3) ◇ X5))) = (((X8 ◇ (X9 ◇ (((X10 ◇ X10) ◇ X8) ◇ (X11 ◇ ((X9 ◇ X12) ◇ (((X13 ◇ X13) ◇ X11) ◇ X12)))))) ◇ (X8 ◇ (X9 ◇ (((X10 ◇ X10) ◇ X8) ◇ (X11 ◇ ((X9 ◇ X12) ◇ (((X13 ◇ X13) ◇ X11) ◇ X12))))))) ◇ ((X8 ◇ (X9 ◇ (((X10 ◇ X10) ◇ X8) ◇ (X11 ◇ ((X9 ◇ X12) ◇ (((X13 ◇ X13) ◇ X11) ◇ X12)))))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ ((X4 ◇ X5) ◇ (((X6 ◇ X6) ◇ X3) ◇ X5))) ◇ ((X1 ◇ X7) ◇ (X4 ◇ X7))))))) ◇ X4))) := superpose eq340 eq11418 -- forward demodulation 11418,340
  have eq11901 (X0 X3 X4 X5 X6 X8 X9 X10 X11 X12 X13 : G) : (X3 ◇ ((X4 ◇ X5) ◇ (((X6 ◇ X6) ◇ X3) ◇ X5))) = (((X8 ◇ (X9 ◇ (((X10 ◇ X10) ◇ X8) ◇ (X11 ◇ ((X9 ◇ X12) ◇ (((X13 ◇ X13) ◇ X11) ◇ X12)))))) ◇ (X8 ◇ (X9 ◇ (((X10 ◇ X10) ◇ X8) ◇ (X11 ◇ ((X9 ◇ X12) ◇ (((X13 ◇ X13) ◇ X11) ◇ X12))))))) ◇ ((X8 ◇ (X9 ◇ (((X10 ◇ X10) ◇ X8) ◇ (X11 ◇ ((X9 ◇ X12) ◇ (((X13 ◇ X13) ◇ X11) ◇ X12)))))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4))) := superpose eq4056 eq11672 -- forward demodulation 11672,4056
  have eq12011 (X0 X3 X4 X5 X6 X8 : G) : (X3 ◇ ((X4 ◇ X5) ◇ (((X6 ◇ X6) ◇ X3) ◇ X5))) = (((X8 ◇ X8) ◇ (X8 ◇ X8)) ◇ ((X8 ◇ X8) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4))) := superpose eq365 eq11901 -- forward demodulation 11901,365
  have eq12690 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X6 ◇ X6)) ◇ (X7 ◇ X7)) ◇ sK0) ◇ sK2) ◇ ((((((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X6 ◇ X6)) ◇ (X7 ◇ X7)) ◇ sK1) ◇ sK2))) := superpose eq47 eq5224 -- superposition 5224,47
  have eq20212 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : sK0 ≠ (sK1 ◇ (((((((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X6 ◇ X6) ◇ (X7 ◇ X7))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X8 ◇ X8)) ◇ sK0) ◇ sK2) ◇ ((((((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X6 ◇ X6) ◇ (X7 ◇ X7))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X8 ◇ X8)) ◇ sK1) ◇ sK2))) := superpose eq47 eq12690 -- superposition 12690,47
  have eq36850 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X4) ◇ (X4 ◇ X4))) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X4) ◇ (X4 ◇ X4)))) ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X4) ◇ (X4 ◇ X4))) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X4) ◇ (X4 ◇ X4))))) ◇ sK0)))) := superpose eq12011 eq20212 -- superposition 20212,12011
  subsumption eq36850 eq11668

theorem Equation42323216_implies_Equation67953907 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation67953907 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation48273682_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation48273682
#print axioms HNAllLaws.Equation48273989_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation48273989
#print axioms HNAllLaws.Equation58075659_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation58075659
#print axioms HNAllLaws.Equation58095929_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation58095929
#print axioms HNAllLaws.Equation58130179_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation58130179
#print axioms HNAllLaws.Equation58130628_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation58130628
#print axioms HNAllLaws.Equation58131718_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation58131718
#print axioms HNAllLaws.Equation58131745_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation58131745
#print axioms HNAllLaws.Equation58131773_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation58131773
#print axioms HNAllLaws.Equation67953907_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation67953907
