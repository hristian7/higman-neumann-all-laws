import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation75667651_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation75667651 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X4 ◇ X1)) ◇ (X2 ◇ X4))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ ((((X5 ◇ X5) ◇ X6) ◇ (X7 ◇ (X1 ◇ X2))) ◇ (((((X3 ◇ X3) ◇ X0) ◇ (X4 ◇ X1)) ◇ (X2 ◇ X4)) ◇ X7))) = X6 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ X3)) ◇ (X3 ◇ X5)) = ((X1 ◇ X2) ◇ ((X0 ◇ (X6 ◇ X1)) ◇ (X2 ◇ X6))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2)) ◇ X5) ◇ ((((X6 ◇ X6) ◇ X7) ◇ X0) ◇ (X5 ◇ (X3 ◇ X4)))) = X7 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X2) ◇ X3) ◇ (X0 ◇ (X3 ◇ (((X5 ◇ X5) ◇ X0) ◇ (X2 ◇ (X4 ◇ X4)))))) = X1 := superpose eq6 eq6 -- superposition 6,6
  have eq21 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ (X3 ◇ X2)) ◇ (((X4 ◇ X4) ◇ X3) ◇ (X0 ◇ X0))) = X1 := superpose eq6 eq11 -- superposition 11,6
  have eq23 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ (X4 ◇ X4)))) ◇ X5) ◇ (X0 ◇ (X5 ◇ X3))) = X1 := superpose eq11 eq6 -- superposition 6,11
  have eq80 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X3 ◇ X4)) ◇ (X4 ◇ X3)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq110 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ X0) = ((X3 ◇ X4) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X5 ◇ X3)) ◇ (X4 ◇ X5))) := superpose eq21 eq9 -- superposition 9,21
  have eq136 (X0 X2 : G) : (X2 ◇ X2) = (X0 ◇ X0) := superpose eq6 eq110 -- forward demodulation 110,6
  have eq195 (X0 X1 X2 : G) : (X1 ◇ (X2 ◇ X2)) = (X1 ◇ (X0 ◇ X0)) := superpose eq21 eq8 -- superposition 8,21
  have eq283 (X0 X1 X3 X4 : G) : ((X0 ◇ X0) ◇ (((X3 ◇ X3) ◇ X1) ◇ (X4 ◇ X4))) = X1 := superpose eq136 eq21 -- superposition 21,136
  have eq285 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq136 eq7 -- superposition 7,136
  have eq373 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X3 ◇ X0) = ((((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ X4))) ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)) ◇ X8) ◇ (X0 ◇ (X8 ◇ (X6 ◇ X7)))) := superpose eq21 eq10 -- superposition 10,21
  have eq434 (X0 X3 X5 X6 X7 X8 : G) : (X3 ◇ X0) = ((((X3 ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)) ◇ X8) ◇ (X0 ◇ (X8 ◇ (X6 ◇ X7)))) := superpose eq283 eq373 -- forward demodulation 373,283
  have eq760 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq195 eq285 -- superposition 285,195
  have eq898 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ sK1) ◇ sK2))) := superpose eq195 eq760 -- superposition 760,195
  have eq1052 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ sK0) ◇ sK2) ◇ ((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ sK1) ◇ sK2))) := superpose eq195 eq898 -- superposition 898,195
  have eq1137 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq80 eq80 -- superposition 80,80
  have eq1144 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X0 ◇ ((((((X8 ◇ X8) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3))) ◇ (X9 ◇ X6)) ◇ (X7 ◇ X9)) ◇ X5) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ (X6 ◇ X7))))) = X3 := superpose eq8 eq80 -- superposition 80,8
  have eq1179 (X0 X1 X2 X3 : G) : (X1 ◇ X3) = ((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X3))) := superpose eq80 eq6 -- superposition 6,80
  have eq1208 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ (X3 ◇ X3)) ◇ (X4 ◇ X4)) = X0 := superpose eq80 eq195 -- superposition 195,80
  have eq1244 (X0 X1 X2 X3 X4 X8 : G) : (X0 ◇ (((X8 ◇ X8) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3))) ◇ ((X4 ◇ X4) ◇ X0))) = X3 := superpose eq434 eq1144 -- forward demodulation 1144,434
  have eq1267 (X0 X2 X3 X4 : G) : (X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X0))) = X3 := superpose eq1137 eq1244 -- forward demodulation 1244,1137
  have eq1710 (X0 X1 X2 X4 X5 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = ((X0 ◇ X5) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X2))) := superpose eq21 eq23 -- superposition 23,21
  have eq1975 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq1179 eq1710 -- forward demodulation 1710,1179
  have eq2210 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X3 ◇ X3)) ◇ (X4 ◇ X4)) ◇ sK0) ◇ sK2) ◇ ((((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X3 ◇ X3)) ◇ (X4 ◇ X4)) ◇ sK1) ◇ sK2))) := superpose eq195 eq1052 -- superposition 1052,195
  have eq2255 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X3 ◇ X3)) ◇ (X4 ◇ X4)) ◇ sK0) ◇ (((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X3 ◇ X3)) ◇ (X4 ◇ X4)) ◇ sK1))) := superpose eq1975 eq2210 -- forward demodulation 2210,1975
  have eq2265 (X1 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq1208 eq2255 -- forward demodulation 2255,1208
  subsumption eq2265 eq1267

theorem Equation42323216_implies_Equation75667651 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation75667651 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation89176740 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation89176740 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation89178865_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation89178865 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ X3) ◇ (X1 ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ ((((X3 ◇ X3) ◇ X0) ◇ X4) ◇ (X2 ◇ X4))))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((((X4 ◇ X4) ◇ X0) ◇ X5) ◇ (X1 ◇ X5))) ◇ X0)) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X6 ◇ X6) ◇ X6) = (((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ (X1 ◇ ((((X3 ◇ X3) ◇ X2) ◇ ((((X4 ◇ X4) ◇ X0) ◇ X5) ◇ (X6 ◇ X5))) ◇ X0)))) := superpose eq6 eq8 -- superposition 8,6
  have eq14 (X0 X1 : G) : (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (X0 ◇ X0)) = X1 := superpose eq6 eq8 -- superposition 8,6
  have eq26 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ ((((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ ((((X4 ◇ X4) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) ◇ ((X4 ◇ X4) ◇ X4))) ◇ X5) ◇ (X6 ◇ X5))) ◇ X7) ◇ (X4 ◇ X7))) ◇ (((X1 ◇ X1) ◇ X0) ◇ ((((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ ((((X4 ◇ X4) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) ◇ ((X4 ◇ X4) ◇ X4))) ◇ X5) ◇ (X6 ◇ X5))) ◇ X7) ◇ (X4 ◇ X7)))) ◇ (((X1 ◇ X1) ◇ X0) ◇ ((((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ ((((X4 ◇ X4) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) ◇ ((X4 ◇ X4) ◇ X4))) ◇ X5) ◇ (X6 ◇ X5))) ◇ X7) ◇ (X4 ◇ X7)))) ◇ X0) = X6 := superpose eq9 eq8 -- superposition 8,9
  have eq27 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X8 ◇ X8) ◇ X8) ◇ ((X8 ◇ X8) ◇ X8)) ◇ ((X8 ◇ X8) ◇ X8)) = (((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ (X1 ◇ ((((X3 ◇ X3) ◇ X2) ◇ ((((X4 ◇ X4) ◇ X0) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X7) ◇ (X8 ◇ X7))) ◇ X6)) ◇ X0)))) := superpose eq9 eq8 -- superposition 8,9
  have eq28 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1))) ◇ ((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1))) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((((X4 ◇ X4) ◇ X0) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X7) ◇ (X1 ◇ X7))) ◇ X6)) ◇ X0)) = X3 := superpose eq9 eq6 -- superposition 6,9
  have eq32 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X0) = (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ (X2 ◇ X2)))) := superpose eq14 eq6 -- superposition 6,14
  have eq105 (X0 X2 : G) : ((X2 ◇ X2) ◇ X0) = ((X0 ◇ X0) ◇ X0) := superpose eq32 eq8 -- superposition 8,32
  have eq175 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((X2 ◇ X2) ◇ X1) := superpose eq105 eq105 -- superposition 105,105
  have eq229 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X1) = (((X2 ◇ X2) ◇ X2) ◇ (X3 ◇ (X2 ◇ ((((X4 ◇ X4) ◇ X3) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) := superpose eq105 eq8 -- superposition 8,105
  have eq240 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq8 eq229 -- forward demodulation 229,8
  have eq575 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ X3)))) = X3 := superpose eq240 eq6 -- superposition 6,240
  have eq592 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq240 eq105 -- superposition 105,240
  have eq594 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq240 eq7 -- superposition 7,240
  have eq623 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ (X1 ◇ ((((X3 ◇ X3) ◇ X2) ◇ X4) ◇ (X0 ◇ X0))))) = X4 := superpose eq240 eq8 -- superposition 8,240
  have eq626 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X0 ◇ X0) ◇ X1) = (((X2 ◇ X2) ◇ X2) ◇ (X3 ◇ (X2 ◇ ((((X4 ◇ X4) ◇ X3) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X1) ◇ (X0 ◇ X0))) ◇ X6)))) := superpose eq240 eq12 -- superposition 12,240
  have eq1394 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq175 eq240 -- superposition 240,175
  have eq1860 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) = (((X3 ◇ X3) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)))) := superpose eq592 eq12 -- superposition 12,592
  have eq1863 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X3 ◇ (X2 ◇ X2)))))) = X3 := superpose eq592 eq8 -- superposition 8,592
  have eq1992 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ X3)) ◇ (X0 ◇ X0))) = X2 := superpose eq592 eq6 -- superposition 6,592
  have eq2009 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ X3)) ◇ (X0 ◇ X0))) = X2 := superpose eq592 eq1992 -- forward demodulation 1992,592
  have eq2041 (X2 X3 : G) : (X3 ◇ (X2 ◇ X2)) = X3 := superpose eq575 eq1863 -- forward demodulation 1863,575
  have eq2043 (X1 X2 : G) : ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq575 eq1860 -- forward demodulation 1860,575
  have eq2053 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ X3)) ◇ (X0 ◇ X0))) = X2 := superpose eq592 eq2009 -- forward demodulation 2009,592
  have eq2067 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ X3))) = X2 := superpose eq2041 eq2053 -- forward demodulation 2053,2041
  have eq2074 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq2041 eq2067 -- forward demodulation 2067,2041
  have eq2185 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) = (((X3 ◇ X3) ◇ X3) ◇ (X4 ◇ (X3 ◇ ((((X5 ◇ X5) ◇ X4) ◇ ((((X6 ◇ X6) ◇ X7) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1))) ◇ (X8 ◇ X8))) ◇ X7)))) := superpose eq175 eq27 -- superposition 27,175
  have eq2229 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X4 ◇ X4) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) ◇ ((X4 ◇ X4) ◇ X4)) = (((X5 ◇ X5) ◇ X5) ◇ (X6 ◇ (X5 ◇ ((((X7 ◇ X7) ◇ X6) ◇ (((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ (X4 ◇ X3))) ◇ X2)) ◇ (X8 ◇ X8))))) := superpose eq175 eq27 -- superposition 27,175
  have eq2286 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((X9 ◇ X9) ◇ X9) = ((((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (X0 ◇ ((((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X7) ◇ (X8 ◇ X7))) ◇ X6)) ◇ X4)))) ◇ (X9 ◇ (((X8 ◇ X8) ◇ X8) ◇ (X10 ◇ X10)))) := superpose eq27 eq32 -- superposition 32,27
  have eq2292 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 : G) : (((((X9 ◇ X9) ◇ X9) ◇ ((X9 ◇ X9) ◇ X9)) ◇ ((X9 ◇ X9) ◇ X9)) ◇ ((((X10 ◇ X10) ◇ X11) ◇ (((((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (X0 ◇ ((((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X7) ◇ (X8 ◇ X7))) ◇ X6)) ◇ X4)))) ◇ X12) ◇ (X9 ◇ X12))) ◇ ((X8 ◇ X8) ◇ X8))) = X11 := superpose eq27 eq9 -- superposition 9,27
  have eq2309 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (X0 ◇ ((((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X7) ◇ (X8 ◇ X7))) ◇ X6)) ◇ X4)))) = ((X9 ◇ X9) ◇ ((X8 ◇ X8) ◇ X8)) := superpose eq27 eq175 -- superposition 175,27
  have eq2378 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (X0 ◇ ((((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X7) ◇ (X8 ◇ X7))) ◇ X6)) ◇ X4)))) = X8 := superpose eq2074 eq2309 -- forward demodulation 2309,2074
  have eq2387 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 : G) : (X9 ◇ ((((X10 ◇ X10) ◇ X11) ◇ (((((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (X0 ◇ ((((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X7) ◇ (X8 ◇ X7))) ◇ X6)) ◇ X4)))) ◇ X12) ◇ (X9 ◇ X12))) ◇ ((X8 ◇ X8) ◇ X8))) = X11 := superpose eq2043 eq2292 -- forward demodulation 2292,2043
  have eq2391 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X9 ◇ X9) ◇ X9) = ((((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (X0 ◇ ((((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X7) ◇ (X8 ◇ X7))) ◇ X6)) ◇ X4)))) ◇ (X9 ◇ ((X8 ◇ X8) ◇ X8))) := superpose eq2041 eq2286 -- forward demodulation 2286,2041
  have eq2429 (X0 X1 X2 X3 X4 : G) : ((((X4 ◇ X4) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) ◇ ((X4 ◇ X4) ◇ X4)) = (((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ (X4 ◇ X3))) ◇ X2) := superpose eq623 eq2229 -- forward demodulation 2229,623
  have eq2468 (X0 X1 X2 X8 : G) : ((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) = ((X8 ◇ X8) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1))) := superpose eq626 eq2185 -- forward demodulation 2185,626
  have eq2562 (X8 X9 X10 X11 X12 : G) : (X9 ◇ ((((X10 ◇ X10) ◇ X11) ◇ ((X8 ◇ X12) ◇ (X9 ◇ X12))) ◇ ((X8 ◇ X8) ◇ X8))) = X11 := superpose eq2378 eq2387 -- forward demodulation 2387,2378
  have eq2565 (X8 X9 : G) : ((X9 ◇ X9) ◇ X9) = (X8 ◇ (X9 ◇ ((X8 ◇ X8) ◇ X8))) := superpose eq2378 eq2391 -- forward demodulation 2391,2378
  have eq2588 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ (X4 ◇ X3))) ◇ X2) = X4 := superpose eq2043 eq2429 -- forward demodulation 2429,2043
  have eq2616 (X0 X1 X2 X8 : G) : ((X8 ◇ X8) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1))) = X2 := superpose eq2043 eq2468 -- forward demodulation 2468,2043
  have eq3106 (X0 X1 X2 X3 X4 : G) : (((((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)))) ◇ ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)))) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0))) = X4 := superpose eq592 eq28 -- superposition 28,592
  have eq3237 (X0 X1 X2 X3 X4 : G) : (((((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)))) ◇ ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)))) ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2))) = X4 := superpose eq2041 eq3106 -- forward demodulation 3106,2041
  have eq3386 (X0 X1 X2 X3 X4 : G) : (((((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)))) ◇ ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ X0) ◇ X2))) = X4 := superpose eq592 eq3237 -- forward demodulation 3237,592
  have eq3462 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ X0) ◇ X2))) = X4 := superpose eq2043 eq3386 -- forward demodulation 3386,2043
  have eq3489 (X0 X2 X3 X4 : G) : (X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ X0) ◇ X2))) = X4 := superpose eq2043 eq3462 -- forward demodulation 3462,2043
  have eq5514 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ ((((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ X6) ◇ (X7 ◇ X6))) ◇ X8) ◇ ((X5 ◇ X5) ◇ X8))) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ ((((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ X6) ◇ (X7 ◇ X6))) ◇ X8) ◇ ((X5 ◇ X5) ◇ X8)))) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ ((((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ X6) ◇ (X7 ◇ X6))) ◇ X8) ◇ ((X5 ◇ X5) ◇ X8)))) ◇ X2) = X7 := superpose eq1394 eq26 -- superposition 26,1394
  have eq5654 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ ((((X6 ◇ X6) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X7) ◇ (X8 ◇ X7))) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (X0 ◇ (X2 ◇ X2)))))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ ((((X6 ◇ X6) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X7) ◇ (X8 ◇ X7))) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (X0 ◇ (X2 ◇ X2))))))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ ((((X6 ◇ X6) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X7) ◇ (X8 ◇ X7))) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (X0 ◇ (X2 ◇ X2))))))) ◇ X4) = X8 := superpose eq32 eq26 -- superposition 26,32
  have eq5668 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((X5 ◇ X5) ◇ X6) ◇ (((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2))) ◇ X3) ◇ (X4 ◇ X3))) ◇ X2)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2))) ◇ X3) ◇ (X4 ◇ X3))) ◇ X2))) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2))) ◇ X3) ◇ (X4 ◇ X3))) ◇ X2))) ◇ X6) = X4 := superpose eq2041 eq26 -- superposition 26,2041
  have eq5825 (X0 X2 X3 X4 X5 X6 : G) : ((((((X5 ◇ X5) ◇ X6) ◇ (((X0 ◇ X0) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (X4 ◇ X3))) ◇ X2)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X0 ◇ X0) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (X4 ◇ X3))) ◇ X2))) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X0 ◇ X0) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (X4 ◇ X3))) ◇ X2))) ◇ X6) = X4 := superpose eq2074 eq5668 -- forward demodulation 5668,2074
  have eq5839 (X0 X1 X3 X4 X5 X6 X7 X8 : G) : ((((((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ ((((X6 ◇ X6) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X7) ◇ (X8 ◇ X7))) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0)))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ ((((X6 ◇ X6) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X7) ◇ (X8 ◇ X7))) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0))))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ ((((X6 ◇ X6) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X7) ◇ (X8 ◇ X7))) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0))))) ◇ X4) = X8 := superpose eq2041 eq5654 -- forward demodulation 5654,2041
  have eq5957 (X0 X1 X2 X3 X5 X6 X7 X8 : G) : ((((((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X6) ◇ (X7 ◇ X6))) ◇ X8) ◇ ((X5 ◇ X5) ◇ X8))) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X6) ◇ (X7 ◇ X6))) ◇ X8) ◇ ((X5 ◇ X5) ◇ X8)))) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X6) ◇ (X7 ◇ X6))) ◇ X8) ◇ ((X5 ◇ X5) ◇ X8)))) ◇ X2) = X7 := superpose eq2074 eq5514 -- forward demodulation 5514,2074
  have eq6059 (X4 X5 X6 : G) : ((((((X5 ◇ X5) ◇ X6) ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X6) ◇ X4)) ◇ X6) = X4 := superpose eq2588 eq5825 -- forward demodulation 5825,2588
  have eq6073 (X0 X1 X3 X4 X5 X7 X8 : G) : ((((((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ X7) ◇ (X8 ◇ X7))) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0)))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ X7) ◇ (X8 ◇ X7))) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0))))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((X5 ◇ X5) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ X7) ◇ (X8 ◇ X7))) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0))))) ◇ X4) = X8 := superpose eq2074 eq5839 -- forward demodulation 5839,2074
  have eq6141 (X1 X2 X5 X7 X8 : G) : ((((((X1 ◇ X1) ◇ X2) ◇ ((X7 ◇ X8) ◇ ((X5 ◇ X5) ◇ X8))) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X7 ◇ X8) ◇ ((X5 ◇ X5) ◇ X8)))) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X7 ◇ X8) ◇ ((X5 ◇ X5) ◇ X8)))) ◇ X2) = X7 := superpose eq2616 eq5957 -- forward demodulation 5957,2616
  have eq6192 (X0 X1 X5 X7 X8 : G) : ((((X5 ◇ X5) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ X7) ◇ (X8 ◇ X7))) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0))) = X8 := superpose eq6059 eq6073 -- forward demodulation 6073,6059
  have eq6236 (X5 X7 X8 : G) : ((X7 ◇ X8) ◇ ((X5 ◇ X5) ◇ X8)) = X7 := superpose eq6059 eq6141 -- forward demodulation 6141,6059
  have eq6251 (X0 X1 X5 X7 X8 : G) : ((((X5 ◇ X5) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X7) ◇ (X8 ◇ X7))) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0))) = X8 := superpose eq592 eq6192 -- forward demodulation 6192,592
  have eq6267 (X0 X1 X8 : G) : ((X8 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0))) = X8 := superpose eq2616 eq6251 -- forward demodulation 6251,2616
  have eq7604 (X0 X1 : G) : (X1 ◇ X0) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X1)) := superpose eq6236 eq2565 -- superposition 2565,6236
  have eq8015 (X0 X1 X2 X3 : G) : ((X1 ◇ (X0 ◇ X2)) ◇ (((((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) ◇ ((X3 ◇ X3) ◇ X2)) ◇ X0)) = X1 := superpose eq6236 eq6267 -- superposition 6267,6236
  have eq8102 (X0 X1 X2 X3 : G) : ((X1 ◇ (X0 ◇ X2)) ◇ ((X2 ◇ (X3 ◇ X3)) ◇ X0)) = X1 := superpose eq7604 eq8015 -- forward demodulation 8015,7604
  have eq8140 (X0 X1 X2 : G) : ((X1 ◇ (X0 ◇ X2)) ◇ (X2 ◇ X0)) = X1 := superpose eq2041 eq8102 -- forward demodulation 8102,2041
  have eq8511 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ (X3 ◇ X2)) = (X1 ◇ ((X0 ◇ X0) ◇ ((X3 ◇ X3) ◇ X3))) := superpose eq8140 eq2562 -- superposition 2562,8140
  have eq8560 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ X2)) = (X0 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X1))) := superpose eq8140 eq6236 -- superposition 6236,8140
  have eq8583 (X1 X2 X3 : G) : ((X1 ◇ X2) ◇ (X3 ◇ X2)) = (X1 ◇ (X3 ◇ (X3 ◇ X3))) := superpose eq8560 eq8511 -- forward demodulation 8511,8560
  have eq8635 (X1 X2 X3 : G) : (X1 ◇ X3) = ((X1 ◇ X2) ◇ (X3 ◇ X2)) := superpose eq2041 eq8583 -- forward demodulation 8583,2041
  have eq9514 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq8635 eq594 -- superposition 594,8635
  subsumption eq9514 eq3489

theorem Equation42323216_implies_Equation89178865 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation89178865 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation89180041_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation89180041 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X3) ◇ (X2 ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((((X3 ◇ X3) ◇ X3) ◇ X4) ◇ (((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X4))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X0 ◇ X0) ◇ X0) ◇ X4) ◇ (X3 ◇ X4))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (X3 ◇ (((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X3 ◇ X3) ◇ X3) ◇ X4) ◇ (X5 ◇ X4))))) = X5 := superpose eq6 eq9 -- superposition 9,6
  have eq12 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ (X4 ◇ ((X2 ◇ ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (X0 ◇ X3)))) ◇ ((((X4 ◇ X4) ◇ X4) ◇ X5) ◇ (X6 ◇ X5))))) = X6 := superpose eq9 eq9 -- superposition 9,9
  have eq15 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X6 ◇ X6) ◇ X5) = (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ ((((X3 ◇ X3) ◇ X3) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X4) ◇ (X5 ◇ X4))) ◇ X0)))) := superpose eq6 eq9 -- superposition 9,6
  have eq17 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq6 eq9 -- superposition 9,6
  have eq19 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ ((((X4 ◇ X4) ◇ X4) ◇ X5) ◇ ((X2 ◇ ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (X0 ◇ X3)))) ◇ X5))) = X4 := superpose eq9 eq6 -- superposition 6,9
  have eq22 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ (X0 ◇ (((((X1 ◇ X1) ◇ X1) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5)) ◇ (X3 ◇ (X2 ◇ ((((X3 ◇ X3) ◇ X3) ◇ X4) ◇ (X0 ◇ X4))))))) = X2 := superpose eq9 eq8 -- superposition 8,9
  have eq27 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4))) ◇ X0) ◇ X3))) = X2 := superpose eq6 eq8 -- superposition 8,6
  have eq30 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X3) ◇ (((X4 ◇ X4) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X3))) ◇ X0)) = X2 := superpose eq6 eq8 -- superposition 8,6
  have eq34 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X0 ◇ X0) ◇ X0) ◇ X4) ◇ (((((((X3 ◇ X3) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ ((X3 ◇ X3) ◇ X3)) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5)) ◇ X4))))) = X3 := superpose eq8 eq6 -- superposition 6,8
  have eq37 (X0 X1 X2 X4 X5 : G) : ((((X2 ◇ X2) ◇ X2) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4)) = (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0)) := superpose eq8 eq9 -- superposition 9,8
  have eq40 (X3 X5 X6 : G) : ((((((X3 ◇ X3) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ ((X3 ◇ X3) ◇ X3)) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5)) = X3 := superpose eq9 eq34 -- forward demodulation 34,9
  have eq51 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq17 eq17 -- superposition 17,17
  have eq60 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ ((X1 ◇ X1) ◇ X3))) = X2 := superpose eq17 eq6 -- superposition 6,17
  have eq168 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq51 eq17 -- superposition 17,51
  have eq209 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X5 ◇ X5)) = (X0 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) := superpose eq17 eq37 -- superposition 37,17
  have eq222 (X0 X1 X2 X3 X4 : G) : (((X3 ◇ X3) ◇ X1) ◇ (X4 ◇ X4)) = ((((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0)) := superpose eq17 eq37 -- superposition 37,17
  have eq256 (X0 X1 X2 X4 : G) : ((X1 ◇ X1) ◇ X1) = ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)) ◇ (X4 ◇ X4)) := superpose eq37 eq17 -- superposition 17,37
  have eq312 (X1 X3 X4 : G) : ((X1 ◇ X1) ◇ X1) = (((X3 ◇ X3) ◇ X1) ◇ (X4 ◇ X4)) := superpose eq256 eq222 -- forward demodulation 222,256
  have eq316 (X0 X2 X3 : G) : (X0 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) = X0 := superpose eq17 eq209 -- forward demodulation 209,17
  have eq405 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq168 eq7 -- superposition 7,168
  have eq740 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ X0)) = (X1 ◇ (X2 ◇ (((((X1 ◇ X1) ◇ X1) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ ((((X2 ◇ X2) ◇ X2) ◇ (X5 ◇ X5)) ◇ X0)))) := superpose eq17 eq11 -- superposition 11,17
  have eq749 (X0 X1 X2 X3 X4 X5 X6 : G) : (X2 ◇ (X3 ◇ (((((X2 ◇ X2) ◇ X2) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4)) ◇ ((((X3 ◇ X3) ◇ X3) ◇ X6) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1)))))) = X6 := superpose eq51 eq11 -- superposition 11,51
  have eq808 (X2 X3 X4 X5 X6 : G) : (X2 ◇ (X3 ◇ (((((X2 ◇ X2) ◇ X2) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4)) ◇ (((X3 ◇ X3) ◇ X3) ◇ X6)))) = X6 := superpose eq316 eq749 -- forward demodulation 749,316
  have eq809 (X0 X1 X2 X3 X4 X6 X7 : G) : ((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ X0)) = (X1 ◇ (X2 ◇ (((((X1 ◇ X1) ◇ X1) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X0)))) := superpose eq312 eq740 -- forward demodulation 740,312
  have eq832 (X0 X6 X7 : G) : ((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ X0)) = X0 := superpose eq808 eq809 -- forward demodulation 809,808
  have eq1220 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ ((X3 ◇ ((X4 ◇ X4) ◇ ((((X3 ◇ X3) ◇ X3) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5)))) ◇ X2))) ◇ X0) = X1 := superpose eq19 eq40 -- superposition 40,19
  have eq1226 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ ((((((X4 ◇ X4) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) ◇ ((X4 ◇ X4) ◇ X4)) ◇ X5) ◇ (X4 ◇ X5)))))) ◇ X0) = X2 := superpose eq19 eq9 -- superposition 9,19
  have eq1240 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X5) ◇ (X4 ◇ X5)))))) ◇ X0) = X2 := superpose eq832 eq1226 -- forward demodulation 1226,832
  have eq1243 (X0 X1 X2 X3 : G) : ((((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2))) ◇ X0) = X1 := superpose eq60 eq1220 -- forward demodulation 1220,60
  have eq1301 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X0) = X2 := superpose eq316 eq1240 -- forward demodulation 1240,316
  have eq1304 (X0 X1 X2 X3 : G) : ((X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2))) ◇ X0) = X1 := superpose eq832 eq1243 -- forward demodulation 1243,832
  have eq1473 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((((X4 ◇ X4) ◇ X4) ◇ X5) ◇ (((X6 ◇ X6) ◇ ((((X3 ◇ X3) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ ((X3 ◇ X3) ◇ X3))) ◇ X5))) ◇ X4)))) = X3 := superpose eq30 eq6 -- superposition 6,30
  have eq1554 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((((X4 ◇ X4) ◇ X4) ◇ X5) ◇ (((X3 ◇ X3) ◇ X3) ◇ X5))) ◇ X4)))) = X3 := superpose eq832 eq1473 -- forward demodulation 1473,832
  have eq1891 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (X0 ◇ X0)) = (((((((X1 ◇ X1) ◇ X1) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ ((((X1 ◇ X1) ◇ X1) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3))) ◇ ((((X1 ◇ X1) ◇ X1) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3))) ◇ ((((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X5) ◇ (X2 ◇ X5))) := superpose eq12 eq11 -- superposition 11,12
  have eq1916 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (X0 ◇ X0)) = (((((((X1 ◇ X1) ◇ X1) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ ((((X1 ◇ X1) ◇ X1) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3))) ◇ ((((X1 ◇ X1) ◇ X1) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3))) ◇ ((X2 ◇ X5) ◇ (X2 ◇ X5))) := superpose eq832 eq1891 -- forward demodulation 1891,832
  have eq2002 (X0 X1 X3 X4 : G) : (X1 ◇ (X0 ◇ X0)) = ((((((X1 ◇ X1) ◇ X1) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ ((((X1 ◇ X1) ◇ X1) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3))) ◇ ((((X1 ◇ X1) ◇ X1) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3))) := superpose eq312 eq1916 -- forward demodulation 1916,312
  have eq2016 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq60 eq2002 -- forward demodulation 2002,60
  have eq2257 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) = (((X4 ◇ X4) ◇ X5) ◇ (X6 ◇ (X5 ◇ ((((X6 ◇ X6) ◇ X6) ◇ ((((X7 ◇ X7) ◇ X7) ◇ (X8 ◇ (X3 ◇ ((((X8 ◇ X8) ◇ X8) ◇ X9) ◇ (X0 ◇ X9))))) ◇ X0)) ◇ X7)))) := superpose eq9 eq15 -- superposition 15,9
  have eq2300 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((((X3 ◇ X3) ◇ X3) ◇ X4) ◇ (((X5 ◇ X5) ◇ X5) ◇ X4))) ◇ X3)))) ◇ X6) ◇ ((X7 ◇ X7) ◇ X6)) = X5 := superpose eq15 eq40 -- superposition 40,15
  have eq2367 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : (((X6 ◇ X6) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((((X3 ◇ X3) ◇ X3) ◇ X4) ◇ (X5 ◇ X4))) ◇ X3))))) ◇ (X8 ◇ X8)) = X5 := superpose eq15 eq17 -- superposition 17,15
  have eq2387 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((((X3 ◇ X3) ◇ X3) ◇ X4) ◇ (sK0 ◇ X4))) ◇ X3)))) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq15 eq405 -- superposition 405,15
  have eq2648 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X6 ◇ X6) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((((X3 ◇ X3) ◇ X3) ◇ X4) ◇ (X5 ◇ X4))) ◇ X3))))) = X5 := superpose eq2016 eq2367 -- forward demodulation 2367,2016
  have eq2671 (X5 X6 X7 : G) : ((X5 ◇ X6) ◇ ((X7 ◇ X7) ◇ X6)) = X5 := superpose eq1554 eq2300 -- forward demodulation 2300,1554
  have eq2703 (X0 X3 X4 X5 X6 X7 X8 X9 : G) : (((X4 ◇ X4) ◇ X5) ◇ (X6 ◇ (X5 ◇ ((((X6 ◇ X6) ◇ X6) ◇ ((((X7 ◇ X7) ◇ X7) ◇ (X8 ◇ (X3 ◇ ((((X8 ◇ X8) ◇ X8) ◇ X9) ◇ (X0 ◇ X9))))) ◇ X0)) ◇ X7)))) = X3 := superpose eq832 eq2257 -- forward demodulation 2257,832
  have eq2965 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ ((((X3 ◇ X3) ◇ X3) ◇ ((((X4 ◇ X4) ◇ X4) ◇ (X5 ◇ ((X6 ◇ ((X7 ◇ X7) ◇ ((((X6 ◇ X6) ◇ X6) ◇ X8) ◇ (sK0 ◇ X8)))) ◇ ((((X5 ◇ X5) ◇ X5) ◇ X9) ◇ (X0 ◇ X9))))) ◇ X0)) ◇ X4)))) ◇ sK2) ◇ (((X10 ◇ X10) ◇ sK1) ◇ sK2))) := superpose eq12 eq2387 -- superposition 2387,12
  have eq3009 (X6 X7 X8 X10 : G) : sK0 ≠ (sK1 ◇ (((X6 ◇ ((X7 ◇ X7) ◇ ((((X6 ◇ X6) ◇ X6) ◇ X8) ◇ (sK0 ◇ X8)))) ◇ sK2) ◇ (((X10 ◇ X10) ◇ sK1) ◇ sK2))) := superpose eq2703 eq2965 -- forward demodulation 2965,2703
  have eq4722 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ ((X2 ◇ X2) ◇ ((((X0 ◇ X0) ◇ X1) ◇ X3) ◇ (sK0 ◇ X3)))) ◇ sK2) ◇ (((X4 ◇ X4) ◇ sK1) ◇ sK2))) := superpose eq168 eq3009 -- superposition 3009,168
  have eq4860 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((((X4 ◇ X4) ◇ X4) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5))) ◇ X4) ◇ X3))) = X2 := superpose eq168 eq27 -- superposition 27,168
  have eq5184 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ X3))) = X2 := superpose eq1304 eq4860 -- forward demodulation 4860,1304
  have eq5454 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : sK0 ≠ (sK1 ◇ (((X6 ◇ ((X7 ◇ X7) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((((X3 ◇ X3) ◇ X3) ◇ X4) ◇ ((sK0 ◇ ((X5 ◇ X5) ◇ X6)) ◇ X4))) ◇ X3)))))) ◇ sK2) ◇ (((X8 ◇ X8) ◇ sK1) ◇ sK2))) := superpose eq15 eq4722 -- superposition 4722,15
  have eq5469 (X5 X6 X8 : G) : sK0 ≠ (sK1 ◇ (((X6 ◇ (sK0 ◇ ((X5 ◇ X5) ◇ X6))) ◇ sK2) ◇ (((X8 ◇ X8) ◇ sK1) ◇ sK2))) := superpose eq2648 eq5454 -- forward demodulation 5454,2648
  have eq6126 (X0 X1 X2 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ ((((((((sK0 ◇ sK0) ◇ sK0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ (X3 ◇ (X0 ◇ ((((X3 ◇ X3) ◇ X3) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4))))) ◇ X0) ◇ sK2) ◇ (((X6 ◇ X6) ◇ sK1) ◇ sK2))) := superpose eq22 eq5469 -- superposition 5469,22
  have eq6153 (X0 X1 X2 X3 X6 : G) : sK0 ≠ (sK1 ◇ ((((((((sK0 ◇ sK0) ◇ sK0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ (X3 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X3)))) ◇ X0) ◇ sK2) ◇ (((X6 ◇ X6) ◇ sK1) ◇ sK2))) := superpose eq2671 eq6126 -- forward demodulation 6126,2671
  have eq6184 (X0 X3 X6 : G) : sK0 ≠ (sK1 ◇ ((((((sK0 ◇ sK0) ◇ sK0) ◇ (X3 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X3)))) ◇ X0) ◇ sK2) ◇ (((X6 ◇ X6) ◇ sK1) ◇ sK2))) := superpose eq2671 eq6153 -- forward demodulation 6153,2671
  have eq7916 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((sK0 ◇ sK0) ◇ sK0) ◇ (X1 ◇ X0)) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X1)) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq40 eq6184 -- superposition 6184,40
  have eq7961 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((sK0 ◇ sK0) ◇ sK0) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq832 eq7916 -- forward demodulation 7916,832
  have eq8318 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ ((sK0 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1))) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq6 eq7961 -- superposition 7961,6
  have eq9275 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ ((sK0 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2))) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq168 eq8318 -- superposition 8318,168
  have eq9730 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ X0) ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ ((sK0 ◇ X3) ◇ (X0 ◇ X3))) ◇ sK2) ◇ (((X4 ◇ X4) ◇ sK1) ◇ sK2))) := superpose eq6 eq9275 -- superposition 9275,6
  have eq9831 (X0 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((sK0 ◇ X3) ◇ (X0 ◇ X3))) ◇ sK2) ◇ (((X4 ◇ X4) ◇ sK1) ◇ sK2))) := superpose eq2671 eq9730 -- forward demodulation 9730,2671
  have eq10252 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((sK0 ◇ X2) ◇ (X1 ◇ X2))) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq168 eq9831 -- superposition 9831,168
  have eq10817 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ (((sK0 ◇ X2) ◇ (sK0 ◇ X2)) ◇ (sK0 ◇ X2))) ◇ X3)))) ◇ X0) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq30 eq10252 -- superposition 10252,30
  have eq10848 (X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ (((sK0 ◇ X2) ◇ (sK0 ◇ X2)) ◇ (sK0 ◇ X2))) ◇ X3)) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq1301 eq10817 -- forward demodulation 10817,1301
  have eq10927 (X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ ((((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ ((sK0 ◇ X2) ◇ X3)) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq832 eq10848 -- forward demodulation 10848,832
  have eq11317 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ ((sK0 ◇ X1) ◇ X2)) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq168 eq10927 -- superposition 10927,168
  have eq11844 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((sK0 ◇ (X0 ◇ X0)) ◇ (sK0 ◇ (X0 ◇ X0))) ◇ (sK0 ◇ (X0 ◇ X0))) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq37 eq11317 -- superposition 11317,37
  have eq11861 (X0 X3 : G) : sK0 ≠ (sK1 ◇ (((((sK0 ◇ (X0 ◇ X0)) ◇ (sK0 ◇ (X0 ◇ X0))) ◇ (sK0 ◇ (X0 ◇ X0))) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq2671 eq11844 -- forward demodulation 11844,2671
  have eq11914 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq5184 eq11861 -- forward demodulation 11861,5184
  subsumption eq11914 eq2016

theorem Equation42323216_implies_Equation89180041 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation89180041 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation89182328_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation89182328 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((((X1 ◇ X1) ◇ X0) ◇ X3) ◇ (X2 ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ X0) ◇ X3) ◇ ((X1 ◇ X1) ◇ X3)) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ ((X0 ◇ X4) ◇ (X2 ◇ X4))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X1 ◇ X1) ◇ X0) ◇ X4) ◇ (X3 ◇ X4))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq20 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X0 ◇ X0)) = X2 := superpose eq6 eq10 -- superposition 10,6
  have eq60 (X0 X1 : G) : (X1 ◇ X1) = (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) ◇ X0) := superpose eq20 eq6 -- superposition 6,20
  have eq158 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ X3) ◇ (X2 ◇ X3))) := superpose eq60 eq9 -- superposition 9,60
  have eq168 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq6 eq158 -- forward demodulation 158,6
  have eq293 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ X3) ◇ (X2 ◇ X3))) = (X0 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0))) := superpose eq168 eq9 -- superposition 9,168
  have eq298 (X0 X2 : G) : (X0 ◇ (X2 ◇ X2)) = X0 := superpose eq168 eq20 -- superposition 20,168
  have eq300 (X0 X1 X2 X3 : G) : (X0 ◇ ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ (((X1 ◇ X1) ◇ X0) ◇ X3))) = X2 := superpose eq168 eq6 -- superposition 6,168
  have eq301 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))) := superpose eq168 eq6 -- superposition 6,168
  have eq325 (X0 X1 X2 X3 : G) : (X0 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0))) = (((X1 ◇ X1) ◇ X2) ◇ (((X1 ◇ X1) ◇ X3) ◇ (X2 ◇ X3))) := superpose eq298 eq293 -- forward demodulation 293,298
  have eq346 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = (X0 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq301 eq325 -- forward demodulation 325,301
  have eq355 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq168 eq346 -- forward demodulation 346,168
  have eq359 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq298 eq355 -- forward demodulation 355,298
  have eq1561 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq359 eq7 -- superposition 7,359
  subsumption eq1561 eq300

theorem Equation42323216_implies_Equation89182328 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation89182328 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation89184615_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation89184615 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((((X2 ◇ X2) ◇ X0) ◇ X3) ◇ (X2 ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (((((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ X3) ◇ X4) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X4))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) = (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X4) ◇ ((X2 ◇ X2) ◇ X4))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X3 ◇ X3) ◇ X0) ◇ X4) ◇ (X3 ◇ X4))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq17 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ (X0 ◇ (X4 ◇ (X5 ◇ (X3 ◇ ((((X0 ◇ X0) ◇ X5) ◇ X6) ◇ (X0 ◇ X6))))))))) = X4 := superpose eq10 eq10 -- superposition 10,10
  have eq20 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq6 eq10 -- superposition 10,6
  have eq21 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ (X4 ◇ (X3 ◇ ((((X0 ◇ X0) ◇ X4) ◇ X5) ◇ (X0 ◇ X5))))))) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq40 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) = (((X5 ◇ X5) ◇ (X1 ◇ X1)) ◇ (X0 ◇ ((X1 ◇ X1) ◇ (X6 ◇ (X3 ◇ ((((X0 ◇ X0) ◇ X6) ◇ X7) ◇ (X0 ◇ X7))))))) := superpose eq10 eq9 -- superposition 9,10
  have eq51 (X0 X1 X2 X3 X4 : G) : (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X3) ◇ ((X1 ◇ X1) ◇ X3)))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq73 (X1 X2 X3 X4 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) = X3 := superpose eq21 eq40 -- forward demodulation 40,21
  have eq86 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq20 eq20 -- superposition 20,20
  have eq208 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ (X2 ◇ X2)) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X5) ◇ ((X2 ◇ X2) ◇ X5))) = ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) := superpose eq86 eq9 -- superposition 9,86
  have eq219 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = (((X2 ◇ X2) ◇ X3) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X4) ◇ (X3 ◇ X4))) := superpose eq86 eq6 -- superposition 6,86
  have eq246 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq86 eq20 -- superposition 20,86
  have eq289 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X2 ◇ X2)) = ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) := superpose eq219 eq208 -- forward demodulation 208,219
  have eq516 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq246 eq7 -- superposition 7,246
  have eq572 (X0 X1 X3 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3))) = X0 := superpose eq20 eq73 -- superposition 73,20
  have eq597 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) = X3 := superpose eq246 eq73 -- superposition 73,246
  have eq647 (X0 X3 : G) : (X3 ◇ (X0 ◇ X0)) = X3 := superpose eq20 eq597 -- forward demodulation 597,20
  have eq972 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq647 eq20 -- superposition 20,647
  have eq981 (X0 X1 X2 X3 X4 : G) : (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X4) ◇ ((X0 ◇ X0) ◇ X4))) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))) := superpose eq647 eq9 -- superposition 9,647
  have eq1052 (X0 X1 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) = (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X4) ◇ ((X0 ◇ X0) ◇ X4))) := superpose eq572 eq981 -- forward demodulation 981,572
  have eq1071 (X0 X1 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) = ((X3 ◇ X3) ◇ ((X1 ◇ X4) ◇ ((X0 ◇ X0) ◇ X4))) := superpose eq647 eq1052 -- forward demodulation 1052,647
  have eq1082 (X0 X1 X3 X4 : G) : ((X0 ◇ X0) ◇ X1) = ((X3 ◇ X3) ◇ ((X1 ◇ X4) ◇ ((X0 ◇ X0) ◇ X4))) := superpose eq647 eq1071 -- forward demodulation 1071,647
  have eq1099 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ ((X3 ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)))) = X3 := superpose eq246 eq51 -- superposition 51,246
  have eq1190 (X0 X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X5) ◇ ((X1 ◇ X1) ◇ X5)))) ◇ X0) = X3 := superpose eq51 eq73 -- superposition 73,51
  have eq1204 (X0 X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X2 ◇ X2) ◇ X3)) ◇ ((X4 ◇ X4) ◇ ((X0 ◇ X5) ◇ ((X1 ◇ X1) ◇ X5)))) ◇ X0) = X3 := superpose eq647 eq1190 -- forward demodulation 1190,647
  have eq1275 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)))) = X3 := superpose eq647 eq1099 -- forward demodulation 1099,647
  have eq1285 (X0 X1 X2 X3 : G) : ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X2 ◇ X2) ◇ X3)) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0) = X3 := superpose eq1082 eq1204 -- forward demodulation 1204,1082
  have eq1341 (X1 X3 X4 : G) : ((X3 ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) = X3 := superpose eq972 eq1275 -- forward demodulation 1275,972
  have eq1351 (X0 X1 X3 : G) : ((X3 ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0) = X3 := superpose eq972 eq1285 -- forward demodulation 1285,972
  have eq1952 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = ((X0 ◇ X0) ◇ X2) := superpose eq246 eq1351 -- superposition 1351,246
  have eq2770 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ (X4 ◇ ((((((X5 ◇ X5) ◇ (X3 ◇ X3)) ◇ ((X5 ◇ X5) ◇ (X3 ◇ X3))) ◇ (X3 ◇ X3)) ◇ X6) ◇ (((X5 ◇ X5) ◇ (X3 ◇ X3)) ◇ X6)))) = (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ (X4 ◇ X0)) := superpose eq51 eq17 -- superposition 17,51
  have eq2887 (X0 X3 X4 X5 X6 : G) : ((X3 ◇ X3) ◇ (X4 ◇ X0)) = (X0 ◇ (X4 ◇ ((((((X5 ◇ X5) ◇ (X3 ◇ X3)) ◇ ((X5 ◇ X5) ◇ (X3 ◇ X3))) ◇ (X3 ◇ X3)) ◇ X6) ◇ (((X5 ◇ X5) ◇ (X3 ◇ X3)) ◇ X6)))) := superpose eq972 eq2770 -- forward demodulation 2770,972
  have eq3013 (X0 X3 X4 X5 X6 : G) : ((X3 ◇ X3) ◇ (X4 ◇ X0)) = (X0 ◇ (X4 ◇ (((((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X3 ◇ X3)) ◇ X6) ◇ ((X5 ◇ X5) ◇ X6)))) := superpose eq647 eq2887 -- forward demodulation 2887,647
  have eq3074 (X0 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X4 ◇ X0)) = (X0 ◇ (X4 ◇ ((X5 ◇ X5) ◇ (X5 ◇ X5)))) := superpose eq289 eq3013 -- forward demodulation 3013,289
  have eq3097 (X0 X3 X4 : G) : (X0 ◇ X4) = ((X3 ◇ X3) ◇ (X4 ◇ X0)) := superpose eq572 eq3074 -- forward demodulation 3074,572
  have eq3199 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ X0) = (X2 ◇ (((X0 ◇ X1) ◇ X5) ◇ ((((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X5))) := superpose eq3097 eq8 -- superposition 8,3097
  have eq3345 (X0 X1 X2 X3 X5 : G) : (X1 ◇ X0) = (X2 ◇ (((X0 ◇ X1) ◇ X5) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2) ◇ X5))) := superpose eq1341 eq3199 -- forward demodulation 3199,1341
  have eq3411 (X0 X1 X2 X3 X5 : G) : (X1 ◇ X0) = (X2 ◇ (((X0 ◇ X1) ◇ X5) ◇ (((X3 ◇ X3) ◇ X2) ◇ X5))) := superpose eq3097 eq3345 -- forward demodulation 3345,3097
  have eq5128 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1952 eq516 -- superposition 516,1952
  have eq5255 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq3411 eq5128 -- forward demodulation 5128,3411
  subsumption eq5255 eq647

theorem Equation42323216_implies_Equation89184615 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation89184615 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation89188156_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation89188156 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ X0) ◇ X1) ◇ (X2 ◇ X1))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X1 ◇ X1)) ◇ (((((X2 ◇ X2) ◇ X0) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (X1 ◇ X1)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : ((((X4 ◇ X4) ◇ X0) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) = (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (((((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (X3 ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (X3 ◇ X2))) ◇ X4) ◇ (X0 ◇ (X4 ◇ ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (X3 ◇ X2))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (((((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (X3 ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (X3 ◇ X2))) ◇ ((X2 ◇ X2) ◇ X3)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (X3 ◇ X2))) ◇ X0)) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ X6) ◇ ((X3 ◇ X5) ◇ (X6 ◇ X5))) = ((((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X0))) ◇ X3) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) := superpose eq9 eq9 -- superposition 9,9
  have eq14 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ X6) ◇ ((((X1 ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ X5) ◇ (X6 ◇ X5))) = ((((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) := superpose eq9 eq9 -- superposition 9,9
  have eq15 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ X6) ◇ ((((((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) ◇ ((X3 ◇ X3) ◇ X2)) ◇ X5) ◇ (X6 ◇ X5))) = (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0))) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) := superpose eq9 eq9 -- superposition 9,9
  have eq34 (X0 X1 X2 X3 : G) : (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0)))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq35 (X0 X1 X2 X3 X4 : G) : (((((X3 ◇ X3) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ X4) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X0))) ◇ (X4 ◇ ((X3 ◇ X3) ◇ X3)))) = X3 := superpose eq9 eq6 -- superposition 6,9
  have eq36 (X0 X1 X2 X3 X4 X5 : G) : ((((X5 ◇ X5) ◇ X2) ◇ ((X5 ◇ X5) ◇ X2)) ◇ ((X5 ◇ X5) ◇ X2)) = (((X3 ◇ X3) ◇ X4) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0))) ◇ X3) ◇ (X4 ◇ X3))) := superpose eq9 eq6 -- superposition 6,9
  have eq38 (X0 X1 X2 X3 X4 X5 : G) : (((X3 ◇ X3) ◇ X4) ◇ ((((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X0))) ◇ X5) ◇ X3) ◇ (X4 ◇ X3))) = X5 := superpose eq9 eq6 -- superposition 6,9
  have eq41 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq42 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X3) ◇ (X4 ◇ X3)) ◇ ((X1 ◇ X3) ◇ (X4 ◇ X3))) ◇ X5) ◇ (((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ (X5 ◇ ((X1 ◇ X3) ◇ (X4 ◇ X3))))) = X4 := superpose eq9 eq6 -- superposition 6,9
  have eq43 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) = (((X3 ◇ X3) ◇ X4) ◇ ((((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X3) ◇ (X4 ◇ X3))) := superpose eq9 eq6 -- superposition 6,9
  have eq44 (X0 X1 X2 X3 X4 X5 : G) : (((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (X3 ◇ X3)) ◇ (((X1 ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ (X3 ◇ X3)))) = X5 := superpose eq9 eq6 -- superposition 6,9
  have eq49 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ X2) = (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0))) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) := superpose eq6 eq15 -- forward demodulation 15,6
  have eq58 (X0 X1 X2 X3 X4 X5 X6 : G) : (X3 ◇ ((((X4 ◇ X4) ◇ X5) ◇ (X6 ◇ X6)) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X0))) ◇ X3) ◇ X6) ◇ ((X6 ◇ X6) ◇ X6)) ◇ (X6 ◇ X6)))) = X5 := superpose eq9 eq8 -- superposition 8,9
  have eq67 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X5)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0))) ◇ (X5 ◇ X5)))) = X4 := superpose eq9 eq8 -- superposition 8,9
  have eq71 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) = (X0 ◇ ((X2 ◇ X4) ◇ (((((X5 ◇ X5) ◇ X0) ◇ (X6 ◇ X6)) ◇ (((((X7 ◇ X7) ◇ (X4 ◇ X4)) ◇ X6) ◇ ((X6 ◇ X6) ◇ X6)) ◇ (X6 ◇ X6))) ◇ X4))) := superpose eq8 eq9 -- superposition 9,8
  have eq73 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) = ((((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ X5)) ◇ (((((X6 ◇ X6) ◇ (X3 ◇ X3)) ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) ◇ (X5 ◇ X5))) := superpose eq8 eq6 -- superposition 6,8
  have eq74 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ ((((X5 ◇ X5) ◇ X6) ◇ X1) ◇ (((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)) ◇ (((((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ (X3 ◇ X3))) ◇ X1))) = X6 := superpose eq8 eq6 -- superposition 6,8
  have eq93 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X1) = ((((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) := superpose eq9 eq41 -- superposition 41,9
  have eq107 (X0 X1 X3 : G) : ((X3 ◇ X3) ◇ X0) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) := superpose eq41 eq6 -- superposition 6,41
  have eq160 (X0 X1 X2 X3 : G) : (((((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (X3 ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (X3 ◇ X2))) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq6 eq10 -- superposition 10,6
  have eq207 (X0 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq107 eq7 -- superposition 7,107
  have eq273 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3))) = X2 := superpose eq107 eq6 -- superposition 6,107
  have eq321 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X5)) ◇ (((X1 ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) ◇ (X5 ◇ X5))) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X5)) ◇ (((X1 ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) ◇ (X5 ◇ X5)))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2))) ◇ ((((X6 ◇ X6) ◇ X7) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X5)) ◇ (((X1 ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) ◇ (X5 ◇ X5)))) ◇ X4)) = X7 := superpose eq9 eq11 -- superposition 11,9
  have eq400 (X1 X3 X4 X5 X6 X7 : G) : (X1 ◇ ((((X6 ◇ X6) ◇ X7) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X5)) ◇ (((X1 ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) ◇ (X5 ◇ X5)))) ◇ X4)) = X7 := superpose eq273 eq321 -- forward demodulation 321,273
  have eq405 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq107 eq207 -- superposition 207,107
  have eq465 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X2) ◇ (X3 ◇ X2)))) = X0 := superpose eq34 eq107 -- superposition 107,34
  have eq2153 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq107 eq405 -- superposition 405,107
  have eq2265 (X0 X1 X2 X3 X4 X6 : G) : ((((((X0 ◇ X0) ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ X0) ◇ (X1 ◇ X0))) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) ◇ (X6 ◇ X6)) = X3 := superpose eq49 eq160 -- superposition 160,49
  have eq2285 (X0 X2 : G) : (X0 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) = X0 := superpose eq160 eq41 -- superposition 41,160
  have eq2322 (X3 X4 X6 : G) : (((X3 ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) ◇ (X6 ◇ X6)) = X3 := superpose eq6 eq2265 -- forward demodulation 2265,6
  have eq2369 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ sK1) ◇ sK2))) := superpose eq107 eq2153 -- superposition 2153,107
  have eq2483 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq8 eq400 -- superposition 400,8
  have eq3176 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (((((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2))) ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2)))) ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2))))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2))) ◇ X0) ◇ (X1 ◇ X0))) ◇ (((((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2))) ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2)))) ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2)))))) = X7 := superpose eq12 eq41 -- superposition 41,12
  have eq3245 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X4 ◇ X4)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2))) ◇ X0) ◇ (X1 ◇ X0))) ◇ (X4 ◇ X4))) = X7 := superpose eq465 eq3176 -- forward demodulation 3176,465
  have eq3438 (X0 X1 X2 X3 X4 X7 : G) : (X7 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2))) ◇ X0) ◇ (X1 ◇ X0))) ◇ (X4 ◇ X4))) = X7 := superpose eq2483 eq3245 -- forward demodulation 3245,2483
  have eq5001 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) = (((X4 ◇ X4) ◇ X5) ◇ (((X0 ◇ ((((((X6 ◇ X6) ◇ X0) ◇ (X7 ◇ X7)) ◇ (((X2 ◇ X7) ◇ ((X7 ◇ X7) ◇ X7)) ◇ (X7 ◇ X7))) ◇ ((((X6 ◇ X6) ◇ X0) ◇ (X7 ◇ X7)) ◇ (((X2 ◇ X7) ◇ ((X7 ◇ X7) ◇ X7)) ◇ (X7 ◇ X7)))) ◇ ((((X6 ◇ X6) ◇ X0) ◇ (X7 ◇ X7)) ◇ (((X2 ◇ X7) ◇ ((X7 ◇ X7) ◇ X7)) ◇ (X7 ◇ X7))))) ◇ X4) ◇ (X5 ◇ X4))) := superpose eq44 eq43 -- superposition 43,44
  have eq5136 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) = (((X4 ◇ X4) ◇ X5) ◇ (((X0 ◇ ((((((X6 ◇ X6) ◇ X0) ◇ (X7 ◇ X7)) ◇ X2) ◇ ((((X6 ◇ X6) ◇ X0) ◇ (X7 ◇ X7)) ◇ X2)) ◇ ((((X6 ◇ X6) ◇ X0) ◇ (X7 ◇ X7)) ◇ X2))) ◇ X4) ◇ (X5 ◇ X4))) := superpose eq2322 eq5001 -- forward demodulation 5001,2322
  have eq5336 (X0 X2 X4 X5 X6 X7 : G) : (((X4 ◇ X4) ◇ X5) ◇ (((X0 ◇ ((((((X6 ◇ X6) ◇ X0) ◇ (X7 ◇ X7)) ◇ X2) ◇ ((((X6 ◇ X6) ◇ X0) ◇ (X7 ◇ X7)) ◇ X2)) ◇ ((((X6 ◇ X6) ◇ X0) ◇ (X7 ◇ X7)) ◇ X2))) ◇ X4) ◇ (X5 ◇ X4))) = X2 := superpose eq41 eq5136 -- forward demodulation 5136,41
  have eq5520 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((((((X8 ◇ X8) ◇ X3) ◇ X9) ◇ ((X9 ◇ X9) ◇ X9)) ◇ X10) ◇ ((X10 ◇ X10) ◇ X10)) = (((X1 ◇ X1) ◇ X2) ◇ (((X0 ◇ ((((((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ X5)) ◇ ((((X6 ◇ X6) ◇ X7) ◇ ((X3 ◇ X6) ◇ (X7 ◇ X6))) ◇ (X5 ◇ X5))) ◇ ((((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ X5)) ◇ ((((X6 ◇ X6) ◇ X7) ◇ ((X3 ◇ X6) ◇ (X7 ◇ X6))) ◇ (X5 ◇ X5)))) ◇ ((((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ X5)) ◇ ((((X6 ◇ X6) ◇ X7) ◇ ((X3 ◇ X6) ◇ (X7 ◇ X6))) ◇ (X5 ◇ X5))))) ◇ X1) ◇ (X2 ◇ X1))) := superpose eq67 eq14 -- superposition 14,67
  have eq5534 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((((((X8 ◇ X8) ◇ X7) ◇ X9) ◇ ((X9 ◇ X9) ◇ X9)) ◇ X10) ◇ ((X10 ◇ X10) ◇ X10)) = (((X5 ◇ X5) ◇ X6) ◇ ((((X7 ◇ (((((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2))) ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2)))) ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2))))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2))) ◇ X0) ◇ (X1 ◇ X0))) ◇ (((((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2))) ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2)))) ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2)))))) ◇ X5) ◇ (X6 ◇ X5))) := superpose eq12 eq14 -- superposition 14,12
  have eq5794 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X1 ◇ X8) ◇ ((X8 ◇ X8) ◇ X8)) ◇ (X6 ◇ X6)) ◇ ((((X7 ◇ X7) ◇ X6) ◇ ((X6 ◇ X6) ◇ X6)) ◇ (X6 ◇ X6))) = (((X4 ◇ X4) ◇ X5) ◇ ((((((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ X4) ◇ (X5 ◇ X4))) := superpose eq14 eq38 -- superposition 38,14
  have eq6240 (X1 X4 X5 X6 X7 X8 : G) : ((((X1 ◇ X8) ◇ ((X8 ◇ X8) ◇ X8)) ◇ (X6 ◇ X6)) ◇ ((((X7 ◇ X7) ◇ X6) ◇ ((X6 ◇ X6) ◇ X6)) ◇ (X6 ◇ X6))) = (((X4 ◇ X4) ◇ X5) ◇ ((((X1 ◇ X1) ◇ X1) ◇ X4) ◇ (X5 ◇ X4))) := superpose eq93 eq5794 -- forward demodulation 5794,93
  have eq6465 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((((((X8 ◇ X8) ◇ X7) ◇ X9) ◇ ((X9 ◇ X9) ◇ X9)) ◇ X10) ◇ ((X10 ◇ X10) ◇ X10)) = (((X5 ◇ X5) ◇ X6) ◇ ((((X7 ◇ (X4 ◇ X4)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ (X3 ◇ X2))) ◇ X0) ◇ (X1 ◇ X0))) ◇ (X4 ◇ X4))) ◇ X5) ◇ (X6 ◇ X5))) := superpose eq465 eq5534 -- forward demodulation 5534,465
  have eq6479 (X3 X5 X6 X7 X8 X9 X10 : G) : ((((X6 ◇ X6) ◇ X7) ◇ ((X3 ◇ X6) ◇ (X7 ◇ X6))) ◇ (X5 ◇ X5)) = ((((((X8 ◇ X8) ◇ X3) ◇ X9) ◇ ((X9 ◇ X9) ◇ X9)) ◇ X10) ◇ ((X10 ◇ X10) ◇ X10)) := superpose eq5336 eq5520 -- forward demodulation 5520,5336
  have eq6606 (X1 X6 X7 X8 : G) : ((((X1 ◇ X8) ◇ ((X8 ◇ X8) ◇ X8)) ◇ (X6 ◇ X6)) ◇ ((((X7 ◇ X7) ◇ X6) ◇ ((X6 ◇ X6) ◇ X6)) ◇ (X6 ◇ X6))) = X1 := superpose eq6 eq6240 -- forward demodulation 6240,6
  have eq6687 (X4 X5 X6 X7 X8 X9 X10 : G) : ((((((X8 ◇ X8) ◇ X7) ◇ X9) ◇ ((X9 ◇ X9) ◇ X9)) ◇ X10) ◇ ((X10 ◇ X10) ◇ X10)) = (((X5 ◇ X5) ◇ X6) ◇ (((X7 ◇ (X4 ◇ X4)) ◇ X5) ◇ (X6 ◇ X5))) := superpose eq3438 eq6465 -- forward demodulation 6465,3438
  have eq6696 (X3 X5 X6 X7 : G) : ((X3 ◇ X3) ◇ X3) = ((((X6 ◇ X6) ◇ X7) ◇ ((X3 ◇ X6) ◇ (X7 ◇ X6))) ◇ (X5 ◇ X5)) := superpose eq93 eq6479 -- forward demodulation 6479,93
  have eq6744 (X1 X6 X7 X8 : G) : ((((X1 ◇ X8) ◇ ((X8 ◇ X8) ◇ X8)) ◇ (X6 ◇ X6)) ◇ (X7 ◇ X7)) = X1 := superpose eq2322 eq6606 -- forward demodulation 6606,2322
  have eq6759 (X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ X7) = (((X5 ◇ X5) ◇ X6) ◇ (((X7 ◇ (X4 ◇ X4)) ◇ X5) ◇ (X6 ◇ X5))) := superpose eq93 eq6687 -- forward demodulation 6687,93
  have eq6784 (X1 X7 : G) : (X1 ◇ (X7 ◇ X7)) = X1 := superpose eq2322 eq6744 -- forward demodulation 6744,2322
  have eq7163 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X0 ◇ X0) ◇ X1) ◇ (((((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X2) ◇ (X3 ◇ X2))) ◇ X0) ◇ (X1 ◇ X0))) ◇ ((((X5 ◇ X5) ◇ X6) ◇ (((X7 ◇ X7) ◇ X5) ◇ (X6 ◇ X5))) ◇ (((X4 ◇ X4) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)))) = X4 := superpose eq36 eq35 -- superposition 35,36
  have eq7500 (X0 X1 X2 X3 X4 X7 : G) : ((((X0 ◇ X0) ◇ X1) ◇ (((((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X2) ◇ (X3 ◇ X2))) ◇ X0) ◇ (X1 ◇ X0))) ◇ (((X7 ◇ X7) ◇ (X7 ◇ X7)) ◇ (X7 ◇ X7))) = X4 := superpose eq6696 eq7163 -- forward demodulation 7163,6696
  have eq7737 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ X1) ◇ (((((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X2) ◇ (X3 ◇ X2))) ◇ X0) ◇ (X1 ◇ X0))) = X4 := superpose eq2285 eq7500 -- forward demodulation 7500,2285
  have eq8273 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ X7) ◇ ((X7 ◇ X7) ◇ X7)) = (((X1 ◇ X1) ◇ X2) ◇ (((((((X3 ◇ X3) ◇ X0) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) ◇ ((((X5 ◇ X5) ◇ (X0 ◇ X6)) ◇ (((X0 ◇ X6) ◇ (X0 ◇ X6)) ◇ (X0 ◇ X6))) ◇ ((X0 ◇ X6) ◇ (X0 ◇ X6)))) ◇ X1) ◇ (X2 ◇ X1))) := superpose eq42 eq12 -- superposition 12,42
  have eq8408 (X0 X1 X2 X3 X4 X5 X7 : G) : ((X0 ◇ X7) ◇ ((X7 ◇ X7) ◇ X7)) = (((X1 ◇ X1) ◇ X2) ◇ (((((((X3 ◇ X3) ◇ X0) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) ◇ (X5 ◇ X5)) ◇ X1) ◇ (X2 ◇ X1))) := superpose eq2322 eq8273 -- forward demodulation 8273,2322
  have eq8590 (X0 X3 X4 X7 : G) : ((X0 ◇ X7) ◇ ((X7 ◇ X7) ◇ X7)) = ((((((X3 ◇ X3) ◇ X0) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) ◇ ((((X3 ◇ X3) ◇ X0) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4))) ◇ ((((X3 ◇ X3) ◇ X0) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4))) := superpose eq6759 eq8408 -- forward demodulation 8408,6759
  have eq8666 (X0 X7 : G) : ((X0 ◇ X7) ◇ ((X7 ◇ X7) ◇ X7)) = X0 := superpose eq273 eq8590 -- forward demodulation 8590,273
  have eq10846 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)) ◇ (((((((X4 ◇ X4) ◇ X5) ◇ (((X6 ◇ X6) ◇ X4) ◇ (X5 ◇ X4))) ◇ ((X7 ◇ X7) ◇ (X7 ◇ X7))) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ (X3 ◇ X3)))) = X0 := superpose eq58 eq107 -- superposition 107,58
  have eq11076 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((X6 ◇ X6) ◇ X4) ◇ (X5 ◇ X4))) ◇ ((X7 ◇ X7) ◇ (X7 ◇ X7))))) = X0 := superpose eq2322 eq10846 -- forward demodulation 10846,2322
  have eq11428 (X0 X1 X2 X3 X6 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ (X6 ◇ X6)))) = X0 := superpose eq6696 eq11076 -- forward demodulation 11076,6696
  have eq11744 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3))) = X0 := superpose eq2285 eq11428 -- forward demodulation 11428,2285
  have eq11988 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq6784 eq11744 -- forward demodulation 11744,6784
  have eq12304 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ sK0) ◇ sK2) ◇ ((((((X0 ◇ X0) ◇ X1) ◇ ((sK1 ◇ X0) ◇ (X1 ◇ X0))) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ sK2))) := superpose eq49 eq2369 -- superposition 2369,49
  have eq12306 (X0 X1 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((sK1 ◇ X0) ◇ (X1 ◇ X0))) ◇ sK2))) := superpose eq8666 eq12304 -- forward demodulation 12304,8666
  have eq12338 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((sK1 ◇ X0) ◇ (X1 ◇ X0))) ◇ sK2))) := superpose eq6784 eq12306 -- forward demodulation 12306,6784
  have eq12781 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((((X1 ◇ X5) ◇ (X6 ◇ X5)) ◇ ((X1 ◇ X5) ◇ (X6 ◇ X5))) ◇ ((X5 ◇ X5) ◇ X6)) ◇ (((((X7 ◇ X7) ◇ X1) ◇ X8) ◇ ((X8 ◇ X8) ◇ X8)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)) ◇ (((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ (X2 ◇ X2))))) = X6 := superpose eq73 eq42 -- superposition 42,73
  have eq13341 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((((X1 ◇ X5) ◇ (X6 ◇ X5)) ◇ ((X1 ◇ X5) ◇ (X6 ◇ X5))) ◇ ((X5 ◇ X5) ◇ X6)) ◇ (((((X7 ◇ X7) ◇ X1) ◇ X8) ◇ ((X8 ◇ X8) ◇ X8)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))))) = X6 := superpose eq2322 eq12781 -- forward demodulation 12781,2322
  have eq13962 (X0 X1 X2 X3 X5 X6 X7 X8 : G) : (((((X1 ◇ X5) ◇ (X6 ◇ X5)) ◇ ((X1 ◇ X5) ◇ (X6 ◇ X5))) ◇ ((X5 ◇ X5) ◇ X6)) ◇ (((((X7 ◇ X7) ◇ X1) ◇ X8) ◇ ((X8 ◇ X8) ◇ X8)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)))) = X6 := superpose eq6784 eq13341 -- forward demodulation 13341,6784
  have eq14534 (X0 X1 X2 X5 X6 X7 X8 : G) : (((((X1 ◇ X5) ◇ (X6 ◇ X5)) ◇ ((X1 ◇ X5) ◇ (X6 ◇ X5))) ◇ ((X5 ◇ X5) ◇ X6)) ◇ (((((X7 ◇ X7) ◇ X1) ◇ X8) ◇ ((X8 ◇ X8) ◇ X8)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)))) = X6 := superpose eq6784 eq13962 -- forward demodulation 13962,6784
  have eq15048 (X0 X1 X5 X6 X7 X8 : G) : (((((X1 ◇ X5) ◇ (X6 ◇ X5)) ◇ ((X1 ◇ X5) ◇ (X6 ◇ X5))) ◇ ((X5 ◇ X5) ◇ X6)) ◇ (((((X7 ◇ X7) ◇ X1) ◇ X8) ◇ ((X8 ◇ X8) ◇ X8)) ◇ ((X0 ◇ X0) ◇ X1))) = X6 := superpose eq6784 eq14534 -- forward demodulation 14534,6784
  have eq15493 (X0 X1 X5 X6 X7 : G) : (((((X1 ◇ X5) ◇ (X6 ◇ X5)) ◇ ((X1 ◇ X5) ◇ (X6 ◇ X5))) ◇ ((X5 ◇ X5) ◇ X6)) ◇ (((X7 ◇ X7) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) = X6 := superpose eq8666 eq15048 -- forward demodulation 15048,8666
  have eq15818 (X0 X1 X6 X7 : G) : (X6 ◇ (((X7 ◇ X7) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) = X6 := superpose eq11988 eq15493 -- forward demodulation 15493,11988
  have eq22366 (X0 X1 X2 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ ((((X5 ◇ X5) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (((((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X2) ◇ (X3 ◇ X2))) ◇ X0) ◇ (X1 ◇ X0))) ◇ ((sK1 ◇ ((X6 ◇ X6) ◇ X4)) ◇ (((X6 ◇ X6) ◇ X4) ◇ ((X6 ◇ X6) ◇ X4)))) ◇ sK2))) := superpose eq36 eq12338 -- superposition 12338,36
  have eq22564 (X0 X1 X2 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ ((((X5 ◇ X5) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (((((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X2) ◇ (X3 ◇ X2))) ◇ X0) ◇ (X1 ◇ X0))) ◇ (sK1 ◇ ((X6 ◇ X6) ◇ X4))) ◇ sK2))) := superpose eq15818 eq22366 -- forward demodulation 22366,15818
  have eq22668 (X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ ((((X5 ◇ X5) ◇ sK0) ◇ sK2) ◇ ((X4 ◇ (sK1 ◇ ((X6 ◇ X6) ◇ X4))) ◇ sK2))) := superpose eq7737 eq22564 -- forward demodulation 22564,7737
  have eq27386 (X0 X1 X2 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ (((((((X4 ◇ X4) ◇ sK1) ◇ (X5 ◇ X5)) ◇ (((((X6 ◇ X6) ◇ (X1 ◇ X1)) ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) ◇ (X5 ◇ X5))) ◇ X1) ◇ ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2))) ◇ sK2))) := superpose eq71 eq22668 -- superposition 22668,71
  have eq27456 (X0 X1 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ (((((((X4 ◇ X4) ◇ sK1) ◇ (X5 ◇ X5)) ◇ (((((X6 ◇ X6) ◇ (X1 ◇ X1)) ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) ◇ (X5 ◇ X5))) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ sK2))) := superpose eq8666 eq27386 -- forward demodulation 27386,8666
  have eq27559 (X0 X1 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ (((((((X4 ◇ X4) ◇ sK1) ◇ (X5 ◇ X5)) ◇ ((X6 ◇ X6) ◇ (X1 ◇ X1))) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ sK2))) := superpose eq2322 eq27456 -- forward demodulation 27456,2322
  have eq27653 (X0 X1 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ (((((((X4 ◇ X4) ◇ sK1) ◇ (X5 ◇ X5)) ◇ (X6 ◇ X6)) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ sK2))) := superpose eq6784 eq27559 -- forward demodulation 27559,6784
  have eq27747 (X0 X1 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ ((((((X4 ◇ X4) ◇ sK1) ◇ (X5 ◇ X5)) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ sK2))) := superpose eq6784 eq27653 -- forward demodulation 27653,6784
  have eq27841 (X0 X1 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ (((((X4 ◇ X4) ◇ sK1) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ sK2))) := superpose eq6784 eq27747 -- forward demodulation 27747,6784
  have eq53900 : sK0 ≠ sK0 := superpose eq74 eq27841 -- superposition 27841,74
  subsumption eq53900 rfl

theorem Equation42323216_implies_Equation89188156 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation89188156 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation89188210_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation89188210 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq7 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ X0) ◇ X3) ◇ (X2 ◇ X3))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((((X3 ◇ X3) ◇ X4) ◇ X3) ◇ (((((X2 ◇ X2) ◇ X0) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3))) = X4 := superpose eq7 eq7 -- superposition 7,7
  have eq9 (X0 X1 X2 X3 X4 : G) : ((((X4 ◇ X4) ◇ X0) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) = (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ (X2 ◇ (X3 ◇ X3)))) := superpose eq7 eq7 -- superposition 7,7
  have eq10 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X3 ◇ X3) ◇ X0) ◇ X3) ◇ (X4 ◇ X3))))) = X4 := superpose eq7 eq7 -- superposition 7,7
  have eq20 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq7 eq10 -- superposition 10,7
  have eq53 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq20 eq20 -- superposition 20,20
  have eq111 (X0 X1 X2 X3 X4 X5 X6 : G) : (X2 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X4) ◇ X3) ◇ (((((X5 ◇ X5) ◇ X2) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5)) ◇ X3))) = X4 := superpose eq53 eq8 -- superposition 8,53
  have eq116 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) = X4 := superpose eq53 eq20 -- superposition 20,53
  have eq140 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((((X0 ◇ X0) ◇ X4) ◇ (X3 ◇ X3)) ◇ (X2 ◇ (X3 ◇ X3)))) = X4 := superpose eq53 eq7 -- superposition 7,53
  have eq165 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ X5) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)) ◇ (X5 ◇ (X3 ◇ X3)))) = (X0 ◇ ((X3 ◇ X3) ◇ (X1 ◇ X1))) := superpose eq20 eq9 -- superposition 9,20
  have eq240 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)) = X2 := superpose eq9 eq20 -- superposition 20,9
  have eq270 (X0 X1 X3 : G) : (X0 ◇ ((X3 ◇ X3) ◇ (X1 ◇ X1))) = X0 := superpose eq140 eq165 -- forward demodulation 165,140
  have eq278 (X2 X3 X4 : G) : ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) = X4 := superpose eq270 eq116 -- backward demodulation 116,270
  have eq369 (X0 X3 : G) : (X3 ◇ (X0 ◇ X0)) = X3 := superpose eq278 eq20 -- backward demodulation 20,278
  have eq378 (X0 X2 X3 : G) : ((X2 ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)) = X2 := superpose eq278 eq240 -- backward demodulation 240,278
  have eq412 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X4) ◇ X3) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) = X4 := superpose eq378 eq111 -- backward demodulation 111,378
  have eq570 (X0 X2 X3 X4 X5 : G) : (X2 ◇ ((((X0 ◇ X0) ◇ X4) ◇ X3) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) = X4 := superpose eq369 eq412 -- forward demodulation 412,369
  have eq654 : sK0 ≠ sK0 := superpose eq570 eq6 -- backward demodulation 6,570
  subsumption eq654 rfl

theorem Equation42323216_implies_Equation89188210 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation89188210 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation89188239_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation89188239 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ X0) ◇ X4) ◇ (X2 ◇ X4))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ ((((X4 ◇ X4) ◇ X5) ◇ X6) ◇ (((((X2 ◇ X2) ◇ X0) ◇ X3) ◇ ((X1 ◇ X1) ◇ X3)) ◇ X6))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X4 ◇ X4) ◇ X0) ◇ X5) ◇ ((X3 ◇ X3) ◇ X5)) = (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X6) ◇ (X2 ◇ X6))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X5 ◇ X5) ◇ X0) ◇ X6) ◇ (X4 ◇ X6))))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ ((((X6 ◇ X6) ◇ X0) ◇ X7) ◇ (X3 ◇ X7))) ◇ X0)) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq20 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq6 eq10 -- superposition 10,6
  have eq44 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X5 ◇ X5) ◇ X0) ◇ X6) ◇ (((((X7 ◇ X7) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X8) ◇ ((X9 ◇ X9) ◇ X8)) ◇ X6))))) = X4 := superpose eq8 eq6 -- superposition 6,8
  have eq50 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))))) ◇ X0) = X3 := superpose eq8 eq10 -- superposition 10,8
  have eq53 (X3 X4 X7 X8 X9 : G) : ((((X7 ◇ X7) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X8) ◇ ((X9 ◇ X9) ◇ X8)) = X4 := superpose eq10 eq44 -- forward demodulation 44,10
  have eq64 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq20 eq20 -- superposition 20,20
  have eq107 (X0 X2 X3 X4 X5 X6 X7 : G) : (((X5 ◇ X5) ◇ X6) ◇ ((((X2 ◇ X2) ◇ X0) ◇ X7) ◇ (X6 ◇ X7))) = (X0 ◇ ((X4 ◇ X4) ◇ (X3 ◇ X3))) := superpose eq20 eq9 -- superposition 9,20
  have eq145 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) = X2 := superpose eq9 eq8 -- superposition 8,9
  have eq203 (X0 X3 X4 : G) : (X0 ◇ ((X4 ◇ X4) ◇ (X3 ◇ X3))) = X0 := superpose eq6 eq107 -- forward demodulation 107,6
  have eq261 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) = X4 := superpose eq64 eq20 -- superposition 20,64
  have eq275 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq64 eq20 -- superposition 20,64
  have eq322 (X2 X3 X4 : G) : ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) = X4 := superpose eq203 eq261 -- forward demodulation 261,203
  have eq648 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ X4) ◇ (((X0 ◇ X0) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X5) ◇ X1))) ◇ X4))) = X3 := superpose eq275 eq8 -- superposition 8,275
  have eq671 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq275 eq7 -- superposition 7,275
  have eq701 (X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ X4) ◇ (((X5 ◇ X5) ◇ X1) ◇ X4))) = X3 := superpose eq322 eq648 -- forward demodulation 648,322
  have eq745 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = ((X0 ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) := superpose eq6 eq53 -- superposition 53,6
  have eq777 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ ((((X4 ◇ X4) ◇ X0) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5))) ◇ X0) = X3 := superpose eq6 eq53 -- superposition 53,6
  have eq782 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X4 ◇ X4)) ◇ (X0 ◇ X0)) = X3 := superpose eq275 eq53 -- superposition 53,275
  have eq881 (X0 X3 : G) : (X3 ◇ (X0 ◇ X0)) = X3 := superpose eq20 eq782 -- forward demodulation 782,20
  have eq886 (X0 X3 X4 X5 X6 : G) : ((X3 ◇ ((((X4 ◇ X4) ◇ X0) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5))) ◇ X0) = X3 := superpose eq322 eq777 -- forward demodulation 777,322
  have eq899 (X0 X3 X4 : G) : ((X0 ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) = X0 := superpose eq322 eq745 -- forward demodulation 745,322
  have eq921 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X3))) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X3))) ◇ sK1) ◇ sK2))) := superpose eq9 eq671 -- superposition 671,9
  have eq1033 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X2) ◇ (X3 ◇ X2))) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4)) = (((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ X3)) ◇ X0) := superpose eq145 eq9 -- superposition 9,145
  have eq1045 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X0) = ((((X1 ◇ X1) ◇ ((X0 ◇ X2) ◇ (X3 ◇ X2))) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4)) := superpose eq322 eq1033 -- forward demodulation 1033,322
  have eq1107 (X0 X1 X2 X3 : G) : (X3 ◇ X0) = ((X1 ◇ X1) ◇ ((X0 ◇ X2) ◇ (X3 ◇ X2))) := superpose eq899 eq1045 -- forward demodulation 1045,899
  have eq1156 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X4 ◇ X4) ◇ X0) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X7) ◇ ((X3 ◇ X3) ◇ X7))) ◇ X6)))) ◇ sK0) ◇ sK2) ◇ (((((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X4 ◇ X4) ◇ X0) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X7) ◇ ((X3 ◇ X3) ◇ X7))) ◇ X6)))) ◇ sK1) ◇ sK2))) := superpose eq11 eq921 -- superposition 921,11
  have eq1221 (X0 X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((X4 ◇ X4) ◇ X0)))) ◇ sK0) ◇ sK2) ◇ (((((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((X4 ◇ X4) ◇ X0)))) ◇ sK1) ◇ sK2))) := superpose eq886 eq1156 -- forward demodulation 1156,886
  have eq2331 (X0 X1 X2 X3 X5 X6 X7 X8 X9 X10 : G) : (((X5 ◇ X5) ◇ ((((X6 ◇ X6) ◇ X7) ◇ X8) ◇ (X3 ◇ X8))) ◇ (X0 ◇ ((X9 ◇ X9) ◇ (X10 ◇ X10)))) = (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X7)) := superpose eq50 eq11 -- superposition 11,50
  have eq2403 (X0 X3 X5 X6 X7 X8 X9 X10 : G) : (((X5 ◇ X5) ◇ ((((X6 ◇ X6) ◇ X7) ◇ X8) ◇ (X3 ◇ X8))) ◇ (X0 ◇ ((X9 ◇ X9) ◇ (X10 ◇ X10)))) = (X3 ◇ (X0 ◇ X7)) := superpose eq322 eq2331 -- forward demodulation 2331,322
  have eq2522 (X0 X3 X5 X6 X7 X8 : G) : (X3 ◇ (X0 ◇ X7)) = (((X5 ◇ X5) ◇ ((((X6 ◇ X6) ◇ X7) ◇ X8) ◇ (X3 ◇ X8))) ◇ X0) := superpose eq203 eq2403 -- forward demodulation 2403,203
  have eq2574 (X0 X3 X6 X7 : G) : (X3 ◇ (X0 ◇ X7)) = ((X3 ◇ ((X6 ◇ X6) ◇ X7)) ◇ X0) := superpose eq1107 eq2522 -- forward demodulation 2522,1107
  have eq2644 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0))) ◇ sK1) ◇ sK2))) := superpose eq64 eq1221 -- superposition 1221,64
  have eq2694 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (sK1 ◇ (X0 ◇ X0))) ◇ sK2))) := superpose eq2574 eq2644 -- forward demodulation 2644,2574
  have eq2751 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ sK1) ◇ sK2))) := superpose eq881 eq2694 -- forward demodulation 2694,881
  have eq2791 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq881 eq2751 -- forward demodulation 2751,881
  have eq2814 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ (sK0 ◇ (X0 ◇ X0))) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq2574 eq2791 -- forward demodulation 2791,2574
  have eq2823 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq701 eq2814 -- forward demodulation 2814,701
  subsumption eq2823 eq881

theorem Equation42323216_implies_Equation89188239 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation89188239 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation90252914 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation90252914 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation75667651_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation75667651
#print axioms HNAllLaws.Equation42323216_implies_Equation89176740
#print axioms HNAllLaws.Equation89178865_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation89178865
#print axioms HNAllLaws.Equation89180041_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation89180041
#print axioms HNAllLaws.Equation89182328_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation89182328
#print axioms HNAllLaws.Equation89184615_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation89184615
#print axioms HNAllLaws.Equation89188156_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation89188156
#print axioms HNAllLaws.Equation89188210_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation89188210
#print axioms HNAllLaws.Equation89188239_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation89188239
#print axioms HNAllLaws.Equation42323216_implies_Equation90252914
