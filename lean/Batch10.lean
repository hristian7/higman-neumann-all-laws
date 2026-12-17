import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation42323216_implies_Equation90263396 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation90263396 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation90271271 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation90271271 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation90276806 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation90276806 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation90290863_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation90290863 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ X3) ◇ ((((X4 ◇ X4) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ X5) ◇ ((((X6 ◇ X6) ◇ X7) ◇ (((((X4 ◇ X4) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3))) ◇ X5)) = X7 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ ((((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ (X1 ◇ X2))) ◇ ((((X4 ◇ X4) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3))) = X6 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3))) ◇ X4) ◇ (X0 ◇ X4)) = X1 := superpose eq6 eq6 -- superposition 6,6
  have eq13 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X4 ◇ (X5 ◇ X5))) ◇ (X2 ◇ X1))) ◇ X0) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq18 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X2) ◇ (X3 ◇ X3)) = (((X0 ◇ X0) ◇ X4) ◇ ((X2 ◇ X1) ◇ X4)) := superpose eq6 eq12 -- superposition 12,6
  have eq24 (X0 X1 X2 X3 X4 : G) : (((X3 ◇ X1) ◇ X4) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)) ◇ X4)) = X3 := superpose eq12 eq6 -- superposition 6,12
  have eq50 (X0 X1 X2 X3 : G) : (X1 ◇ X1) = (X0 ◇ ((X0 ◇ (X3 ◇ X3)) ◇ (X2 ◇ X2))) := superpose eq13 eq12 -- superposition 12,13
  have eq96 (X0 X2 : G) : (X0 ◇ X0) = (X2 ◇ X2) := superpose eq50 eq6 -- superposition 6,50
  have eq236 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq96 eq7 -- superposition 7,96
  have eq413 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2))) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2))) ◇ sK1) ◇ sK2))) := superpose eq50 eq236 -- superposition 236,50
  have eq520 (X0 X1 X2 X3 : G) : (X3 ◇ X2) = (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ (X0 ◇ X0)) := superpose eq13 eq8 -- superposition 8,13
  have eq585 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq6 eq413 -- superposition 413,6
  have eq833 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X3 ◇ X3)) = X1 := superpose eq520 eq13 -- superposition 13,520
  have eq840 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X1) ◇ X3)) := superpose eq520 eq6 -- superposition 6,520
  have eq882 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X0))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X0))) ◇ sK1) ◇ sK2))) := superpose eq520 eq585 -- superposition 585,520
  have eq932 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq520 eq833 -- forward demodulation 833,520
  have eq1071 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X2 ◇ ((((X4 ◇ X4) ◇ X5) ◇ (X6 ◇ (X7 ◇ X7))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ (X3 ◇ X3)) ◇ X1)) ◇ X6))) = X5 := superpose eq18 eq9 -- superposition 9,18
  have eq1221 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ (X1 ◇ X0)) = (((X3 ◇ X4) ◇ ((((X5 ◇ X5) ◇ X6) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X4 ◇ X3))) ◇ X6) := superpose eq18 eq13 -- superposition 13,18
  have eq1306 (X0 X1 X7 : G) : (X0 ◇ X1) = ((X7 ◇ X7) ◇ (X1 ◇ X0)) := superpose eq13 eq1221 -- forward demodulation 1221,13
  have eq1447 (X2 X3 X4 X5 X6 X7 : G) : (X2 ◇ ((((X4 ◇ X4) ◇ X5) ◇ (X6 ◇ (X7 ◇ X7))) ◇ (((X3 ◇ X3) ◇ X2) ◇ X6))) = X5 := superpose eq840 eq1071 -- forward demodulation 1071,840
  have eq1623 (X2 X3 X4 X5 X6 : G) : (X2 ◇ ((((X4 ◇ X4) ◇ X5) ◇ X6) ◇ (((X3 ◇ X3) ◇ X2) ◇ X6))) = X5 := superpose eq932 eq1447 -- forward demodulation 1447,932
  have eq1946 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ (X0 ◇ X2)) ◇ (X3 ◇ X3)) = (((X4 ◇ X4) ◇ ((((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6)) ◇ X1)) ◇ X0) := superpose eq24 eq18 -- superposition 18,24
  have eq2096 (X0 X1 X2 X3 X5 X6 : G) : ((X1 ◇ (X0 ◇ X2)) ◇ (X3 ◇ X3)) = ((X1 ◇ (((X5 ◇ X5) ◇ X2) ◇ (X6 ◇ X6))) ◇ X0) := superpose eq1306 eq1946 -- forward demodulation 1946,1306
  have eq2229 (X0 X1 X2 X3 X5 : G) : ((X1 ◇ (X0 ◇ X2)) ◇ (X3 ◇ X3)) = ((X1 ◇ ((X5 ◇ X5) ◇ X2)) ◇ X0) := superpose eq932 eq2096 -- forward demodulation 2096,932
  have eq2304 (X0 X1 X2 X5 : G) : (X1 ◇ (X0 ◇ X2)) = ((X1 ◇ ((X5 ◇ X5) ◇ X2)) ◇ X0) := superpose eq932 eq2229 -- forward demodulation 2229,932
  have eq2388 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((((X1 ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ X1) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ ((((((X1 ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ X1) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))) ◇ sK1) ◇ sK2))) := superpose eq50 eq882 -- superposition 882,50
  have eq2419 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((((X1 ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ X1) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((((X1 ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ X1) ◇ (sK1 ◇ (X0 ◇ X0))) ◇ sK2))) := superpose eq2304 eq2388 -- forward demodulation 2388,2304
  have eq2457 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((((X1 ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ X1) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((((X1 ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq932 eq2419 -- forward demodulation 2419,932
  have eq2487 (X0 X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ (X2 ◇ X2)) ◇ X1) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ ((((X1 ◇ (X2 ◇ X2)) ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq932 eq2457 -- forward demodulation 2457,932
  have eq2514 (X0 X1 X4 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq932 eq2487 -- forward demodulation 2487,932
  have eq2533 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ (sK0 ◇ (X0 ◇ X0))) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq2304 eq2514 -- forward demodulation 2514,2304
  have eq2548 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq1623 eq2533 -- forward demodulation 2533,1623
  subsumption eq2548 eq932

theorem Equation42323216_implies_Equation90290863 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation90290863 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation102398486_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation102398486 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ X2))) ◇ (((X3 ◇ X3) ◇ X2) ◇ X1)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X2 ◇ (X0 ◇ X3))) = (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (((X5 ◇ X5) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2)) ◇ X1)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ X2) = (((((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ X2))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ X2)))) ◇ X0) ◇ (((X4 ◇ X4) ◇ X1) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ X2))))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ X4))))) ◇ (X0 ◇ X1)) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ (X4 ◇ (X3 ◇ (X0 ◇ X2))))) ◇ X0) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq14 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ X6)) ◇ X0)))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ (X0 ◇ X5))) ◇ X1)) = X2 := superpose eq6 eq10 -- superposition 10,6
  have eq16 (X0 X1 X2 X3 : G) : (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X3))) = (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)) := superpose eq6 eq10 -- superposition 10,6
  have eq23 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (X2 ◇ (X3 ◇ (X0 ◇ (((X4 ◇ X4) ◇ X5) ◇ (X3 ◇ X5))))))) ◇ (X0 ◇ X1)) = X2 := superpose eq10 eq6 -- superposition 6,10
  have eq24 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ X3))))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ X3)))))) ◇ X0) ◇ (((X5 ◇ X5) ◇ X1) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ X3))))))) = X4 := superpose eq10 eq6 -- superposition 6,10
  have eq67 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X5)) ◇ X0)) ◇ (((X6 ◇ X6) ◇ X4) ◇ X5)) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq81 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X3))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq82 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X0)) ◇ X3))) ◇ X6))) = X1 := superpose eq8 eq10 -- superposition 10,8
  have eq117 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X4))) ◇ X1)) = (X0 ◇ (X5 ◇ X1)) := superpose eq81 eq10 -- superposition 10,81
  have eq145 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X0 ◇ X0) ◇ (X0 ◇ (X5 ◇ (X4 ◇ (X6 ◇ ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ (X0 ◇ (X3 ◇ (X4 ◇ X2))))))))) ◇ X6) = X5 := superpose eq11 eq11 -- superposition 11,11
  have eq165 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X5 ◇ X6))) ◇ (((X7 ◇ X7) ◇ X6) ◇ X4))) ◇ X0)) ◇ X5) = X1 := superpose eq8 eq11 -- superposition 11,8
  have eq166 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ X5) = (X0 ◇ (((X4 ◇ X4) ◇ (X3 ◇ (X5 ◇ X2))) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) := superpose eq81 eq11 -- superposition 11,81
  have eq170 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (X2 ◇ ((((X3 ◇ X3) ◇ X4) ◇ X5) ◇ (X0 ◇ (X5 ◇ (X1 ◇ X4))))))) ◇ X0) = X2 := superpose eq11 eq6 -- superposition 6,11
  have eq185 (X0 X1 X2 X5 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X5) ◇ X0)) ◇ X5) = X1 := superpose eq166 eq165 -- forward demodulation 165,166
  have eq214 (X0 X2 X3 X4 X5 : G) : (X0 ◇ X5) = (X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ X3))) := superpose eq10 eq185 -- superposition 185,10
  have eq222 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X2))) = (((X2 ◇ X2) ◇ (X2 ◇ X1)) ◇ X0) := superpose eq185 eq8 -- superposition 8,185
  have eq247 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X5 ◇ X5) ◇ X2) = (((((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X2))) ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X2)) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2)))) ◇ X0)) ◇ X1) ◇ (((X6 ◇ X6) ◇ (X1 ◇ X2)) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2))))) := superpose eq8 eq9 -- superposition 9,8
  have eq278 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((X2 ◇ X2) ◇ X1) := superpose eq9 eq9 -- superposition 9,9
  have eq309 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X7 ◇ X7) = (((X6 ◇ X6) ◇ (X6 ◇ (((((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ X3))))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ X3)))))) ◇ X1) ◇ (((X5 ◇ X5) ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ X3))))))))) ◇ (X4 ◇ X6)) := superpose eq9 eq10 -- superposition 10,9
  have eq335 (X4 X6 X7 : G) : (X7 ◇ X7) = (((X6 ◇ X6) ◇ (X6 ◇ X4)) ◇ (X4 ◇ X6)) := superpose eq24 eq309 -- forward demodulation 309,24
  have eq342 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X5 ◇ X5) ◇ X2) = (((((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X2))) ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X2)) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2)))) ◇ X0)) ◇ X1) ◇ (((X6 ◇ X6) ◇ (X1 ◇ X2)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X1)) ◇ (X1 ◇ X2)))) := superpose eq222 eq247 -- forward demodulation 247,222
  have eq346 (X0 X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ X2) = (((((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X2))) ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X2)) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2)))) ◇ X0)) ◇ X1) ◇ (X2 ◇ X1)) := superpose eq214 eq342 -- forward demodulation 342,214
  have eq348 (X0 X1 X2 X5 : G) : ((X5 ◇ X5) ◇ X2) = (((((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X2))) ◇ ((X1 ◇ X2) ◇ X0)) ◇ X1) ◇ (X2 ◇ X1)) := superpose eq117 eq346 -- forward demodulation 346,117
  have eq441 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq278 eq7 -- superposition 7,278
  have eq453 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ X2))) = X3 := superpose eq278 eq6 -- superposition 6,278
  have eq455 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ X2) = X3 := superpose eq278 eq185 -- superposition 185,278
  have eq464 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ X1)) ◇ X4))) = X2 := superpose eq278 eq81 -- superposition 81,278
  have eq579 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ X3))) = (((X5 ◇ X5) ◇ (X5 ◇ X4)) ◇ (((X6 ◇ X6) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0))) ◇ X5)) := superpose eq335 eq8 -- superposition 8,335
  have eq580 (X0 X1 X2 X3 X4 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ X3))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0))) = X4 := superpose eq335 eq6 -- superposition 6,335
  have eq584 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) ◇ (((X4 ◇ X4) ◇ X3) ◇ (X2 ◇ X3))) = X2 := superpose eq335 eq6 -- superposition 6,335
  have eq585 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) ◇ (X5 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X4))))) = X2 := superpose eq335 eq10 -- superposition 10,335
  have eq678 (X0 X1 X4 : G) : (X4 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0))) = X4 := superpose eq584 eq580 -- forward demodulation 580,584
  have eq679 (X0 X1 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ (X5 ◇ X4)) ◇ (((X6 ◇ X6) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0))) ◇ X5)) = X4 := superpose eq584 eq579 -- forward demodulation 579,584
  have eq694 (X4 X5 X6 : G) : (((X5 ◇ X5) ◇ (X5 ◇ X4)) ◇ ((X6 ◇ X6) ◇ X5)) = X4 := superpose eq678 eq679 -- forward demodulation 679,678
  have eq700 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq278 eq441 -- superposition 441,278
  have eq792 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X5 ◇ X5) ◇ X6) ◇ ((X5 ◇ X5) ◇ X6)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X7 ◇ X6))) = ((((X5 ◇ (X1 ◇ X4)) ◇ (X5 ◇ (X1 ◇ X4))) ◇ ((X5 ◇ (X1 ◇ X4)) ◇ X7)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X5)) ◇ X0))) := superpose eq8 eq16 -- superposition 16,8
  have eq982 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X5 ◇ (X1 ◇ X4)) ◇ (X5 ◇ (X1 ◇ X4))) ◇ ((X5 ◇ (X1 ◇ X4)) ◇ X7)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X5)) ◇ X0))) = (((X6 ◇ X6) ◇ (X6 ◇ X7)) ◇ ((X5 ◇ X5) ◇ X6)) := superpose eq222 eq792 -- forward demodulation 792,222
  have eq1042 (X0 X1 X2 X3 X4 X5 X7 : G) : ((((X5 ◇ (X1 ◇ X4)) ◇ (X5 ◇ (X1 ◇ X4))) ◇ ((X5 ◇ (X1 ◇ X4)) ◇ X7)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X5)) ◇ X0))) = X7 := superpose eq694 eq982 -- forward demodulation 982,694
  have eq1177 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((X5 ◇ (X1 ◇ X4)) ◇ (X5 ◇ (X1 ◇ X4))) ◇ ((X5 ◇ (X1 ◇ X4)) ◇ (X6 ◇ (X7 ◇ ((X5 ◇ X5) ◇ (((X8 ◇ X8) ◇ X9) ◇ (X7 ◇ X9))))))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X5)) ◇ X0))) = X6 := superpose eq8 eq23 -- superposition 23,8
  have eq1242 (X5 X6 X7 X8 X9 : G) : (X6 ◇ (X7 ◇ ((X5 ◇ X5) ◇ (((X8 ◇ X8) ◇ X9) ◇ (X7 ◇ X9))))) = X6 := superpose eq1042 eq1177 -- forward demodulation 1177,1042
  have eq1293 (X6 X7 : G) : (X6 ◇ (X7 ◇ X7)) = X6 := superpose eq453 eq1242 -- forward demodulation 1242,453
  have eq1444 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X3 ◇ X3) ◇ X4) ◇ X5) ◇ (X6 ◇ (X5 ◇ (X2 ◇ X4)))) = (((X2 ◇ X2) ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)))) ◇ X6) := superpose eq335 eq170 -- superposition 170,335
  have eq1506 (X2 X3 X4 X5 X6 : G) : ((((X3 ◇ X3) ◇ X4) ◇ X5) ◇ (X6 ◇ (X5 ◇ (X2 ◇ X4)))) = (((X2 ◇ X2) ◇ X2) ◇ X6) := superpose eq678 eq1444 -- forward demodulation 1444,678
  have eq1576 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X3))) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq8 eq700 -- superposition 700,8
  have eq1595 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ (sK0 ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X3) ◇ X0))) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq222 eq1576 -- forward demodulation 1576,222
  have eq1606 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((sK2 ◇ sK2) ◇ (sK2 ◇ (((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X3) ◇ X0) ◇ sK0))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq222 eq1595 -- forward demodulation 1595,222
  have eq1609 (X0 : G) : sK0 ≠ (sK1 ◇ (((sK2 ◇ sK2) ◇ (sK2 ◇ ((X0 ◇ X0) ◇ sK0))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq455 eq1606 -- forward demodulation 1606,455
  have eq1795 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((((X2 ◇ X2) ◇ (X2 ◇ ((X3 ◇ (X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ X6)))) ◇ X1))) ◇ (((X3 ◇ (X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ X6)))) ◇ X1) ◇ X2)) ◇ (X3 ◇ (X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ X6))))) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ ((X3 ◇ (X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ X6)))) ◇ X1))) ◇ (((X3 ◇ (X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ X6)))) ◇ X1) ◇ X2)) ◇ (X3 ◇ (X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ X6)))))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X4 ◇ ((((X2 ◇ X2) ◇ (X2 ◇ ((X3 ◇ (X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ X6)))) ◇ X1))) ◇ (((X3 ◇ (X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ X6)))) ◇ X1) ◇ X2)) ◇ (X3 ◇ (X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ X6))))))) = X1 := superpose eq348 eq23 -- superposition 23,348
  have eq1819 (X0 X1 X4 : G) : (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X4 ◇ X4)) = X1 := superpose eq585 eq1795 -- forward demodulation 1795,585
  have eq1924 (X0 X1 X4 : G) : ((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq1293 eq1819 -- forward demodulation 1819,1293
  have eq2456 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((sK2 ◇ sK2) ◇ (sK2 ◇ ((X1 ◇ X1) ◇ sK0))) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq278 eq1609 -- superposition 1609,278
  have eq2805 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ X6)) ◇ (X2 ◇ X2))) ◇ (((X7 ◇ X7) ◇ X5) ◇ X6)) = X1 := superpose eq278 eq67 -- superposition 67,278
  have eq2816 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X2 ◇ X1) = ((((((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X2))) ◇ (X0 ◇ X0)) ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ X6)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X2)))) ◇ (((X7 ◇ X7) ◇ X5) ◇ X6)) := superpose eq335 eq67 -- superposition 67,335
  have eq2924 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4)) ◇ X5)) ◇ (((X6 ◇ X6) ◇ X3) ◇ X4)) = X5 := superpose eq278 eq67 -- superposition 67,278
  have eq3144 (X1 X2 X3 X4 X5 X6 X7 : G) : (X2 ◇ X1) = (((((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X2))) ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ X6)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X2)))) ◇ (((X7 ◇ X7) ◇ X5) ◇ X6)) := superpose eq1293 eq2816 -- forward demodulation 2816,1293
  have eq3147 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ X6))) ◇ (((X7 ◇ X7) ◇ X5) ◇ X6)) = X1 := superpose eq1293 eq2805 -- forward demodulation 2805,1293
  have eq3179 (X1 X2 : G) : (X2 ◇ X1) = ((X1 ◇ X1) ◇ (X1 ◇ X2)) := superpose eq2924 eq3144 -- forward demodulation 3144,2924
  have eq3181 (X1 X3 X4 X5 X6 X7 : G) : ((X1 ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ X6))) ◇ (((X7 ◇ X7) ◇ X5) ◇ X6)) = X1 := superpose eq1924 eq3147 -- forward demodulation 3147,1924
  have eq3366 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X3)) ◇ (((X7 ◇ X7) ◇ X2) ◇ X0)) ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X3)) ◇ (((X7 ◇ X7) ◇ X2) ◇ X0))) ◇ ((((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X3)) ◇ (((X7 ◇ X7) ◇ X2) ◇ X0)) ◇ X1)) = ((X3 ◇ X3) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X2))) ◇ X6))) := superpose eq8 eq82 -- superposition 82,8
  have eq3473 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X7) ◇ X2)) ◇ X4))) ◇ X7))) ◇ X8) ◇ (((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X7) ◇ X2)) ◇ X4))) ◇ X7))) ◇ X8)) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X7) ◇ X2)) ◇ X4))) ◇ X7))) ◇ X8) ◇ (X9 ◇ (X8 ◇ X0)))) ◇ (X2 ◇ X2)) = X9 := superpose eq82 eq11 -- superposition 11,82
  have eq3477 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (X1 ◇ (X3 ◇ X3))) = (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X6 ◇ X6) ◇ (((X7 ◇ X7) ◇ X8) ◇ X3)) ◇ X5))) ◇ X8)) ◇ X2))) := superpose eq82 eq16 -- superposition 16,82
  have eq3484 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : (X1 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X1)) ◇ X3))) ◇ X6)) = (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((X7 ◇ X7) ◇ (((X8 ◇ X8) ◇ X9) ◇ X10)) ◇ (X1 ◇ X1))) ◇ (((X11 ◇ X11) ◇ X9) ◇ X10)) := superpose eq82 eq67 -- superposition 67,82
  have eq3496 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : (X1 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X1)) ◇ X3))) ◇ X6)) = (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((X7 ◇ X7) ◇ (((X8 ◇ X8) ◇ X9) ◇ X10))) ◇ (((X11 ◇ X11) ◇ X9) ◇ X10)) := superpose eq1293 eq3484 -- forward demodulation 3484,1293
  have eq3503 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (X1 ◇ (X3 ◇ X3))) = (((X2 ◇ X2) ◇ (X2 ◇ (X3 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X6 ◇ X6) ◇ (((X7 ◇ X7) ◇ X8) ◇ X3)) ◇ X5))) ◇ X8)))) ◇ (X1 ◇ X2)) := superpose eq222 eq3477 -- forward demodulation 3477,222
  have eq3507 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ ((X9 ◇ (X8 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X7) ◇ X2)) ◇ X4))) ◇ X7))) ◇ X8)))) = X9 := superpose eq222 eq3473 -- forward demodulation 3473,222
  have eq3611 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X3)) ◇ (((X7 ◇ X7) ◇ X2) ◇ X0)) ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X3)) ◇ (((X7 ◇ X7) ◇ X2) ◇ X0))) ◇ ((((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X3)) ◇ (((X7 ◇ X7) ◇ X2) ◇ X0)) ◇ X1)) = ((((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X2))) ◇ X6) ◇ X3) := superpose eq3179 eq3366 -- forward demodulation 3366,3179
  have eq3732 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X1)) ◇ X3))) ◇ X6)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) := superpose eq3181 eq3496 -- forward demodulation 3496,3181
  have eq3739 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (X1 ◇ (X3 ◇ X3))) = (((X3 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X6 ◇ X6) ◇ (((X7 ◇ X7) ◇ X8) ◇ X3)) ◇ X5))) ◇ X8)) ◇ X2) ◇ (X1 ◇ X2)) := superpose eq3179 eq3503 -- forward demodulation 3503,3179
  have eq3743 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (((X9 ◇ (X8 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X7) ◇ X2)) ◇ X4))) ◇ X7))) ◇ X8)) ◇ (X2 ◇ X2)) = X9 := superpose eq3179 eq3507 -- forward demodulation 3507,3179
  have eq3816 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X3)) ◇ (((X7 ◇ X7) ◇ X2) ◇ X0)) ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X3)) ◇ (((X7 ◇ X7) ◇ X2) ◇ X0))) ◇ ((((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X3)) ◇ (((X7 ◇ X7) ◇ X2) ◇ X0)) ◇ X1)) = ((((X1 ◇ X2) ◇ X0) ◇ X6) ◇ X3) := superpose eq3179 eq3611 -- forward demodulation 3611,3179
  have eq3915 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ X0) = (X1 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X1)) ◇ X3))) ◇ X6)) := superpose eq3179 eq3732 -- forward demodulation 3732,3179
  have eq3922 (X0 X1 X2 X3 X7 X8 : G) : ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (X1 ◇ (X3 ◇ X3))) = (((X3 ◇ ((X0 ◇ (((X7 ◇ X7) ◇ X8) ◇ X3)) ◇ X8)) ◇ X2) ◇ (X1 ◇ X2)) := superpose eq214 eq3739 -- forward demodulation 3739,214
  have eq3926 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X9 ◇ (X8 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X7) ◇ X2)) ◇ X4))) ◇ X7))) ◇ X8)) = X9 := superpose eq1293 eq3743 -- forward demodulation 3743,1293
  have eq3970 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X2) ◇ X0) ◇ X6) ◇ X3) = (X1 ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X3)) ◇ (((X7 ◇ X7) ◇ X2) ◇ X0))) := superpose eq3179 eq3816 -- forward demodulation 3816,3179
  have eq4024 (X0 X1 X5 X6 : G) : ((X1 ◇ X1) ◇ X0) = (X1 ◇ ((X0 ◇ (((X5 ◇ X5) ◇ X6) ◇ X1)) ◇ X6)) := superpose eq214 eq3915 -- forward demodulation 3915,214
  have eq4029 (X0 X1 X2 X3 X7 X8 : G) : (((X3 ◇ ((X0 ◇ (((X7 ◇ X7) ◇ X8) ◇ X3)) ◇ X8)) ◇ X2) ◇ (X1 ◇ X2)) = ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ X1) := superpose eq1293 eq3922 -- forward demodulation 3922,1293
  have eq4032 (X0 X1 X2 X6 X7 X8 X9 : G) : ((X9 ◇ (X8 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X6 ◇ X6) ◇ X7) ◇ X2)) ◇ X7))) ◇ X8)) = X9 := superpose eq214 eq3926 -- forward demodulation 3926,214
  have eq4069 (X0 X1 X2 X3 X7 X8 : G) : (((X3 ◇ X3) ◇ X0) ◇ X1) = (((X3 ◇ ((X0 ◇ (((X7 ◇ X7) ◇ X8) ◇ X3)) ◇ X8)) ◇ X2) ◇ (X1 ◇ X2)) := superpose eq3179 eq4029 -- forward demodulation 4029,3179
  have eq4071 (X0 X8 X9 : G) : ((X9 ◇ (X8 ◇ X0)) ◇ (X0 ◇ X8)) = X9 := superpose eq464 eq4032 -- forward demodulation 4032,464
  have eq4083 (X0 X1 X2 X3 : G) : (((X3 ◇ X3) ◇ X0) ◇ X1) = ((((X3 ◇ X3) ◇ X0) ◇ X2) ◇ (X1 ◇ X2)) := superpose eq4024 eq4069 -- forward demodulation 4069,4024
  have eq4112 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((sK2 ◇ sK2) ◇ (sK2 ◇ ((X2 ◇ X2) ◇ sK0))) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ sK1))) ◇ ((X1 ◇ sK1) ◇ X0)) ◇ X1) ◇ (sK1 ◇ X1)) ◇ sK2))) := superpose eq348 eq2456 -- superposition 2456,348
  have eq4117 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((sK2 ◇ sK2) ◇ (sK2 ◇ ((X2 ◇ X2) ◇ sK0))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (sK1 ◇ X1)) ◇ sK2))) := superpose eq4071 eq4112 -- forward demodulation 4112,4071
  have eq4132 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (sK1 ◇ X1)) ◇ sK2))) := superpose eq3179 eq4117 -- forward demodulation 4117,3179
  have eq4138 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK1 ◇ X1)))) := superpose eq4083 eq4132 -- forward demodulation 4132,4083
  have eq4419 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ ((X0 ◇ X0) ◇ (sK1 ◇ (X1 ◇ X1))))) := superpose eq278 eq4138 -- superposition 4138,278
  have eq4420 (X0 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq1293 eq4419 -- forward demodulation 4419,1293
  have eq4717 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ sK0))) ◇ ((X1 ◇ sK0) ◇ X0)) ◇ X1) ◇ (sK0 ◇ X1)) ◇ ((X3 ◇ X3) ◇ sK1))) := superpose eq348 eq4420 -- superposition 4420,348
  have eq4738 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ ((X3 ◇ X3) ◇ sK1))) := superpose eq4071 eq4717 -- forward demodulation 4717,4071
  have eq5002 (X0 X2 X3 X4 X5 X6 : G) : (X0 ◇ (X5 ◇ (X6 ◇ X4))) = (X0 ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X5)) ◇ X6)) := superpose eq14 eq185 -- superposition 185,14
  have eq7397 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ (sK0 ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ X1)))) ◇ ((X3 ◇ X3) ◇ sK1))) := superpose eq6 eq4738 -- superposition 4738,6
  have eq11063 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ X4) ◇ (sK0 ◇ (X4 ◇ ((sK0 ◇ sK0) ◇ X3))))))) := superpose eq145 eq7397 -- superposition 7397,145
  have eq11065 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ ((((sK0 ◇ sK0) ◇ (sK0 ◇ sK0)) ◇ (sK0 ◇ sK0)) ◇ sK0)))) := superpose eq1506 eq11063 -- forward demodulation 11063,1506
  have eq11087 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ ((sK0 ◇ sK0) ◇ sK0)))) := superpose eq4071 eq11065 -- forward demodulation 11065,4071
  have eq11105 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ (sK0 ◇ sK0))) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ sK0) ◇ ((X3 ◇ X3) ◇ sK1))) ◇ X0))) := superpose eq8 eq11087 -- superposition 11087,8
  have eq11108 (X0 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ (sK0 ◇ sK0))) ◇ (((X3 ◇ X3) ◇ sK1) ◇ (X0 ◇ sK0)))) := superpose eq5002 eq11105 -- forward demodulation 11105,5002
  have eq11118 (X0 X3 : G) : sK0 ≠ (sK1 ◇ (((sK0 ◇ sK0) ◇ X0) ◇ (((X3 ◇ X3) ◇ sK1) ◇ (X0 ◇ sK0)))) := superpose eq3179 eq11108 -- forward demodulation 11108,3179
  have eq11171 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((sK0 ◇ sK0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (((X2 ◇ X2) ◇ sK0) ◇ X1))) ◇ (((X3 ◇ X3) ◇ sK1) ◇ X0))) := superpose eq185 eq11118 -- superposition 11118,185
  have eq11174 (X0 X1 X2 : G) : sK0 ≠ ((((sK1 ◇ sK1) ◇ X0) ◇ (X1 ◇ X0)) ◇ (((X2 ◇ X2) ◇ sK0) ◇ X1)) := superpose eq3970 eq11171 -- forward demodulation 11171,3970
  have eq12004 (X0 X1 : G) : sK0 ≠ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK0) ◇ (sK1 ◇ sK1))) := superpose eq278 eq11174 -- superposition 11174,278
  have eq12005 (X0 X1 : G) : sK0 ≠ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ sK0)) := superpose eq1293 eq12004 -- forward demodulation 12004,1293
  subsumption eq12005 eq1924

theorem Equation42323216_implies_Equation102398486 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation102398486 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation102401815 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation102401815 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation102402260_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation102402260 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X3))) ◇ (((X0 ◇ X0) ◇ X3) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ X5))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (((((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ X5))) ◇ ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ X5)))) ◇ (((X0 ◇ X0) ◇ X5) ◇ X4)) ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 : G) : (X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 : G) : ((X0 ◇ X3) ◇ (X0 ◇ X3)) = (((X1 ◇ X1) ◇ (X2 ◇ (((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X0 ◇ X3))))) ◇ (X0 ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((((X0 ◇ X0) ◇ X2) ◇ X3) ◇ (X4 ◇ (X3 ◇ (X0 ◇ X2))))) ◇ X0) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq13 (X0 X1 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X0)) := superpose eq6 eq10 -- superposition 10,6
  have eq14 (X0 : G) : (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq10 eq10 -- superposition 10,10
  have eq19 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3))) ◇ X2)) = X0 := superpose eq10 eq6 -- superposition 6,10
  have eq42 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ ((X0 ◇ X0) ◇ X2)) = X0 := superpose eq14 eq6 -- superposition 6,14
  have eq50 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)) = X0 := superpose eq10 eq42 -- forward demodulation 42,10
  have eq121 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq50 eq10 -- superposition 10,50
  have eq162 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (X0 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq10 eq11 -- superposition 11,10
  have eq195 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq121 eq162 -- forward demodulation 162,121
  have eq216 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq121 eq14 -- superposition 14,121
  have eq235 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq121 eq10 -- superposition 10,121
  have eq243 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ (X0 ◇ X0)) := superpose eq121 eq11 -- superposition 11,121
  have eq245 (X0 X1 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq121 eq50 -- superposition 50,121
  have eq249 (X0 X1 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq121 eq245 -- forward demodulation 245,121
  have eq250 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ (X0 ◇ X0)) := superpose eq121 eq243 -- forward demodulation 243,121
  have eq257 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq235 eq250 -- forward demodulation 250,235
  have eq262 (X0 X1 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq249 eq257 -- forward demodulation 257,249
  have eq317 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X0 ◇ X0)))) = (((X3 ◇ X3) ◇ (X4 ◇ X0)) ◇ (((((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X0 ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X0 ◇ X0))))) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X4)) := superpose eq121 eq8 -- superposition 8,121
  have eq334 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ (X2 ◇ (X3 ◇ (X3 ◇ X3)))) ◇ ((X3 ◇ X3) ◇ X2))) = (((X4 ◇ X4) ◇ (X3 ◇ (X3 ◇ X3))) ◇ X0) := superpose eq12 eq8 -- superposition 8,12
  have eq345 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X3))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X3))))) := superpose eq8 eq10 -- superposition 10,8
  have eq371 (X0 X2 : G) : (X2 ◇ X2) = ((X2 ◇ X2) ◇ (X0 ◇ X0)) := superpose eq262 eq345 -- forward demodulation 345,262
  have eq380 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ (X2 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X2))) = (((X4 ◇ X4) ◇ X3) ◇ X0) := superpose eq216 eq334 -- forward demodulation 334,216
  have eq394 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X0 ◇ X0)))) = (((X3 ◇ X3) ◇ (X4 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X4)) := superpose eq262 eq317 -- forward demodulation 317,262
  have eq463 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X3 ◇ X3) ◇ (X4 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X4)) := superpose eq216 eq394 -- forward demodulation 394,216
  have eq620 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ (X0 ◇ X0)))) = (((X3 ◇ X3) ◇ (X4 ◇ X0)) ◇ (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ (X0 ◇ X0)))) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ (X0 ◇ X0))))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X4)) := superpose eq371 eq8 -- superposition 8,371
  have eq625 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)) = X1 := superpose eq371 eq50 -- superposition 50,371
  have eq631 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X3)))) = (((X4 ◇ X4) ◇ (X5 ◇ X0)) ◇ (((((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X3)))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X3))))) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X5)) := superpose eq371 eq8 -- superposition 8,371
  have eq686 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X3)))) = ((((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X3)))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X3))))) ◇ (X2 ◇ X0)) := superpose eq463 eq631 -- forward demodulation 631,463
  have eq693 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ (X0 ◇ X0)))) = ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ (X0 ◇ X0)))) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ (X0 ◇ X0))))) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq463 eq620 -- forward demodulation 620,463
  have eq706 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X3)))) := superpose eq262 eq686 -- forward demodulation 686,262
  have eq709 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq625 eq693 -- forward demodulation 693,625
  have eq716 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq706 eq709 -- forward demodulation 709,706
  have eq730 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = ((X0 ◇ X0) ◇ X0) := superpose eq50 eq716 -- superposition 716,50
  have eq759 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq716 eq371 -- superposition 371,716
  have eq762 (X0 X1 X2 : G) : ((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ X2))) ◇ X1) = X0 := superpose eq716 eq12 -- superposition 12,716
  have eq771 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq716 eq10 -- superposition 10,716
  have eq937 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) = (((X5 ◇ X5) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (((((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) ◇ ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4) ◇ X3)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) := superpose eq13 eq8 -- superposition 8,13
  have eq948 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) = (((X5 ◇ X5) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) ◇ ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4) ◇ X3))) := superpose eq771 eq937 -- forward demodulation 937,771
  have eq969 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) = (((X5 ◇ X5) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) ◇ ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4)))) ◇ (((X0 ◇ X0) ◇ X4) ◇ X3))) := superpose eq121 eq948 -- forward demodulation 948,121
  have eq979 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) = (((X5 ◇ X5) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (((((X0 ◇ X0) ◇ X4) ◇ X3) ◇ (((X0 ◇ X0) ◇ X4) ◇ X3)) ◇ (((X0 ◇ X0) ◇ X4) ◇ X3))) := superpose eq730 eq969 -- forward demodulation 969,730
  have eq982 (X0 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) = ((X5 ◇ X5) ◇ (((((X0 ◇ X0) ◇ X4) ◇ X3) ◇ (((X0 ◇ X0) ◇ X4) ◇ X3)) ◇ (((X0 ◇ X0) ◇ X4) ◇ X3))) := superpose eq371 eq979 -- forward demodulation 979,371
  have eq983 (X0 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ X4) ◇ X3) = ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) := superpose eq625 eq982 -- forward demodulation 982,625
  have eq1091 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq759 eq7 -- superposition 7,759
  have eq1420 (X0 X1 X2 X3 X4 X5 : G) : (((X5 ◇ X5) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ ((((X4 ◇ X4) ◇ X0) ◇ ((X4 ◇ X4) ◇ X0)) ◇ (X3 ◇ X3)))) := superpose eq716 eq380 -- superposition 380,716
  have eq1422 (X0 X1 X2 X3 X4 X5 : G) : (((X5 ◇ X5) ◇ ((X0 ◇ X0) ◇ X4)) ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ ((((X0 ◇ X0) ◇ X4) ◇ ((X0 ◇ X0) ◇ X4)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X0))))) := superpose eq50 eq380 -- superposition 380,50
  have eq1512 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) := superpose eq380 eq716 -- superposition 716,380
  have eq1529 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ (X5 ◇ X1)) = (((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) ◇ ((((X2 ◇ (X5 ◇ X1)) ◇ (X2 ◇ (X5 ◇ X1))) ◇ ((X1 ◇ X1) ◇ X5)) ◇ (X4 ◇ X4))) := superpose eq380 eq6 -- superposition 6,380
  have eq1556 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ ((X0 ◇ X0) ◇ ((sK2 ◇ (X1 ◇ sK1)) ◇ ((sK1 ◇ sK1) ◇ X1))))) := superpose eq380 eq1091 -- superposition 1091,380
  have eq1648 (X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ X1) ◇ (sK2 ◇ (X1 ◇ sK1))))) := superpose eq983 eq1556 -- forward demodulation 1556,983
  have eq1674 (X0 X1 X2 X3 X5 : G) : (X2 ◇ (X5 ◇ X1)) = (((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) ◇ (((X2 ◇ (X5 ◇ X1)) ◇ (X2 ◇ (X5 ◇ X1))) ◇ ((X1 ◇ X1) ◇ X5))) := superpose eq771 eq1529 -- forward demodulation 1529,771
  have eq1763 (X0 X2 X3 X4 X5 : G) : (((X5 ◇ X5) ◇ ((X0 ◇ X0) ◇ X4)) ◇ X2) = (((((X0 ◇ X0) ◇ X4) ◇ ((X0 ◇ X0) ◇ X4)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X0))) ◇ (X2 ◇ X0)) := superpose eq983 eq1422 -- forward demodulation 1422,983
  have eq1765 (X0 X1 X2 X4 X5 : G) : (((X5 ◇ X5) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ (((X4 ◇ X4) ◇ X0) ◇ ((X4 ◇ X4) ◇ X0)))) := superpose eq706 eq1420 -- forward demodulation 1420,706
  have eq1834 (X0 X1 X2 X3 X5 : G) : (X2 ◇ (X5 ◇ X1)) = (((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) ◇ X5) := superpose eq716 eq1674 -- forward demodulation 1674,716
  have eq1889 (X0 X2 X4 X5 : G) : (((X5 ◇ X5) ◇ ((X0 ◇ X0) ◇ X4)) ◇ X2) = ((X4 ◇ X0) ◇ (X2 ◇ X0)) := superpose eq716 eq1763 -- forward demodulation 1763,716
  have eq1891 (X0 X1 X2 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X5 ◇ X5) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X2) := superpose eq771 eq1765 -- forward demodulation 1765,771
  have eq1947 (X0 X2 X4 : G) : (X4 ◇ X2) = ((X4 ◇ X0) ◇ (X2 ◇ X0)) := superpose eq716 eq1889 -- forward demodulation 1889,716
  have eq1949 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ X2) := superpose eq716 eq1891 -- forward demodulation 1891,716
  have eq2013 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ (sK2 ◇ (X0 ◇ X0))))) := superpose eq759 eq1648 -- superposition 1648,759
  have eq2018 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq771 eq2013 -- forward demodulation 2013,771
  have eq2032 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq1947 eq2018 -- forward demodulation 2018,1947
  have eq2293 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ sK1) ◇ (X2 ◇ sK0)) ◇ ((sK0 ◇ sK0) ◇ X2)))) := superpose eq380 eq2032 -- superposition 2032,380
  have eq2294 (X1 X2 : G) : sK0 ≠ (sK1 ◇ (((sK0 ◇ sK0) ◇ X2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ (X2 ◇ sK0)))) := superpose eq983 eq2293 -- forward demodulation 2293,983
  have eq2400 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X3))) = (X0 ◇ (((((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X3))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X3)))) ◇ (((X0 ◇ X0) ◇ X3) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X4) ◇ ((X0 ◇ X0) ◇ X4))))) := superpose eq19 eq8 -- superposition 8,19
  have eq2460 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X3))) = (X0 ◇ (X2 ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X4) ◇ ((X0 ◇ X0) ◇ X4))) ◇ X3))) := superpose eq1834 eq2400 -- forward demodulation 2400,1834
  have eq2557 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X3))) = (X0 ◇ (X2 ◇ (((X0 ◇ X0) ◇ X4) ◇ (X3 ◇ X4)))) := superpose eq1834 eq2460 -- forward demodulation 2460,1834
  have eq2623 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X3))) = (X0 ◇ (X2 ◇ ((X4 ◇ X4) ◇ X3))) := superpose eq1512 eq2557 -- forward demodulation 2557,1512
  have eq2669 (X0 X2 X3 X4 : G) : (X0 ◇ (X2 ◇ ((X4 ◇ X4) ◇ X3))) = ((X0 ◇ X3) ◇ X2) := superpose eq1949 eq2623 -- forward demodulation 2623,1949
  have eq2705 (X0 : G) : sK0 ≠ (sK1 ◇ ((sK0 ◇ sK0) ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((sK0 ◇ ((sK0 ◇ sK0) ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ (sK0 ◇ sK0)))) ◇ sK0)))) := superpose eq195 eq2294 -- superposition 2294,195
  have eq2733 (X0 : G) : sK0 ≠ (sK1 ◇ (((sK0 ◇ ((sK0 ◇ sK0) ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ (sK0 ◇ sK0)))) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq1949 eq2705 -- forward demodulation 2705,1949
  have eq2741 : sK0 ≠ ((sK1 ◇ sK1) ◇ ((sK0 ◇ ((sK0 ◇ sK0) ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ (sK0 ◇ sK0)))) ◇ sK0)) := superpose eq2669 eq2733 -- forward demodulation 2733,2669
  have eq2743 : sK0 ≠ (sK0 ◇ (sK0 ◇ ((sK0 ◇ sK0) ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ (sK0 ◇ sK0))))) := superpose eq1949 eq2741 -- forward demodulation 2741,1949
  have eq2745 : sK0 ≠ ((sK0 ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ (sK0 ◇ sK0))) ◇ sK0) := superpose eq2669 eq2743 -- forward demodulation 2743,2669
  subsumption eq2745 eq762

theorem Equation42323216_implies_Equation102402260 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation102402260 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation102402594_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation102402594 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X3))) ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ X5))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (((X2 ◇ X2) ◇ (((X4 ◇ X4) ◇ X5) ◇ X4)) ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ X4) = (((X1 ◇ X1) ◇ X0) ◇ (((((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ X4))) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ X4)))) ◇ X3) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ X4))))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 : G) : (X0 ◇ ((((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ X1) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ X1)) ◇ X1) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ X1))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X2) ◇ (X0 ◇ X2)) ◇ (X3 ◇ ((((X0 ◇ X2) ◇ (X0 ◇ X2)) ◇ X2) ◇ (X0 ◇ X2))))) ◇ (X0 ◇ ((X0 ◇ X2) ◇ (X0 ◇ X2)))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ X2) ◇ (X4 ◇ (X2 ◇ (X0 ◇ X3))))) ◇ X0) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq55 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X3))) = ((X4 ◇ X4) ◇ (X1 ◇ (X2 ◇ X3))) := superpose eq8 eq8 -- superposition 8,8
  have eq59 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (((X1 ◇ X1) ◇ ((((((X3 ◇ X3) ◇ X4) ◇ X3) ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)) ◇ (X3 ◇ (X5 ◇ X4))) ◇ (((X3 ◇ X3) ◇ X4) ◇ X3))) ◇ X1)) ◇ X5) = X2 := superpose eq8 eq12 -- superposition 12,8
  have eq67 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ (((X1 ◇ X1) ◇ X3) ◇ X1)) ◇ X3))) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq79 (X0 X1 X2 X5 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X5) ◇ X1)) ◇ X5) = X2 := superpose eq6 eq59 -- forward demodulation 59,6
  have eq135 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X2) ◇ (X1 ◇ X2))) = X1 := superpose eq55 eq6 -- superposition 6,55
  have eq163 (X0 X1 X2 X3 X4 X5 X6 : G) : (X6 ◇ X6) = (((X4 ◇ X4) ◇ (X5 ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X3))))) ◇ (((X5 ◇ X5) ◇ (X1 ◇ (X2 ◇ X3))) ◇ X5)) := superpose eq55 eq6 -- superposition 6,55
  have eq164 (X0 X6 : G) : (X0 ◇ X0) = (X6 ◇ X6) := superpose eq6 eq163 -- forward demodulation 163,6
  have eq201 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ ((((((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X3) ◇ (((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X3)) ◇ X3) ◇ (((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X3))) ◇ X2) ◇ (X4 ◇ (X2 ◇ X0)))) ◇ X0) = X4 := superpose eq10 eq12 -- superposition 12,10
  have eq202 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (((X2 ◇ X2) ◇ ((((((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X3) ◇ (((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X3)) ◇ X3) ◇ (((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X3))) ◇ X2)) = X0 := superpose eq10 eq6 -- superposition 6,10
  have eq203 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X2)) = X0 := superpose eq135 eq202 -- forward demodulation 202,135
  have eq204 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X2) ◇ (X4 ◇ (X2 ◇ X0)))) ◇ X0) = X4 := superpose eq135 eq201 -- forward demodulation 201,135
  have eq259 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq164 eq7 -- superposition 7,164
  have eq346 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2))) ◇ sK1) ◇ sK2))) := superpose eq55 eq259 -- superposition 259,55
  have eq454 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (((X1 ◇ X1) ◇ ((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X3) ◇ (X2 ◇ X3))) ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (((X1 ◇ X1) ◇ ((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X3) ◇ (X2 ◇ X3))) ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq8 eq346 -- superposition 346,8
  have eq457 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq135 eq454 -- forward demodulation 454,135
  have eq498 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)) ◇ X4))) ◇ X2) := superpose eq67 eq67 -- superposition 67,67
  have eq510 (X0 X1 X2 X3 : G) : (X1 ◇ (((X0 ◇ X0) ◇ (X2 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X3))) ◇ X0)) = X1 := superpose eq67 eq10 -- superposition 10,67
  have eq543 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq67 eq510 -- forward demodulation 510,67
  have eq545 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ X2) := superpose eq67 eq498 -- forward demodulation 498,67
  have eq581 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X3 ◇ (X2 ◇ X4)) = ((((X5 ◇ X5) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)) ◇ X1))) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X7) ◇ (X6 ◇ X6))) ◇ X7) := superpose eq8 eq79 -- superposition 79,8
  have eq586 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X3) ◇ X2)) ◇ X3) = X2 := superpose eq164 eq79 -- superposition 79,164
  have eq610 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X2 ◇ X2)) = X3 := superpose eq164 eq79 -- superposition 79,164
  have eq646 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X0)) ◇ (X2 ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3)))) = (((X4 ◇ X4) ◇ (X5 ◇ X0)) ◇ (((X5 ◇ X5) ◇ ((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X3) ◇ (X2 ◇ X3))) ◇ X5)) := superpose eq79 eq11 -- superposition 11,79
  have eq648 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X0)) ◇ (X2 ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3)))) = (((X4 ◇ X4) ◇ (X5 ◇ X0)) ◇ (((X2 ◇ X3) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X3)) ◇ X5)) := superpose eq545 eq646 -- forward demodulation 646,545
  have eq677 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X2)) = X3 := superpose eq543 eq610 -- forward demodulation 610,543
  have eq697 (X0 X2 X3 : G) : (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X3) ◇ X2)) ◇ X3) = X2 := superpose eq545 eq586 -- forward demodulation 586,545
  have eq701 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X3 ◇ (X2 ◇ X4)) = ((((X5 ◇ X5) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)) ◇ X1))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X7)) ◇ X7) := superpose eq543 eq581 -- forward demodulation 581,543
  have eq711 (X0 X1 X2 X3 X5 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X0)) ◇ (X2 ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3)))) = ((X0 ◇ X5) ◇ (((X2 ◇ X3) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X3)) ◇ X5)) := superpose eq545 eq648 -- forward demodulation 648,545
  have eq735 (X0 X2 X3 : G) : ((X3 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = X3 := superpose eq545 eq677 -- forward demodulation 677,545
  have eq749 (X0 X2 X3 : G) : ((X2 ◇ ((X0 ◇ X0) ◇ X3)) ◇ X3) = X2 := superpose eq545 eq697 -- forward demodulation 697,545
  have eq753 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X3 ◇ (X2 ◇ X4)) = ((((X5 ◇ X5) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)) ◇ X1))) ◇ ((X6 ◇ X6) ◇ X7)) ◇ X7) := superpose eq545 eq701 -- forward demodulation 701,545
  have eq758 (X0 X1 X2 X3 X5 : G) : ((X0 ◇ X5) ◇ (((X2 ◇ X3) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X3)) ◇ X5)) = (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X0)) ◇ X2) := superpose eq543 eq711 -- forward demodulation 711,543
  have eq785 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ (X2 ◇ X4)) = ((X5 ◇ X5) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)) ◇ X1))) := superpose eq749 eq753 -- forward demodulation 753,749
  have eq790 (X0 X2 X3 X5 : G) : ((X0 ◇ X5) ◇ (((X2 ◇ X3) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X3)) ◇ X5)) = ((X0 ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3))) ◇ X2) := superpose eq545 eq758 -- forward demodulation 758,545
  have eq801 (X0 X1 X2 X3 X4 : G) : (X3 ◇ (X2 ◇ X4)) = ((((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2))) := superpose eq545 eq785 -- forward demodulation 785,545
  have eq805 (X0 X2 X3 X5 : G) : (X0 ◇ X2) = ((X0 ◇ X5) ◇ (((X2 ◇ X3) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X3)) ◇ X5)) := superpose eq543 eq790 -- forward demodulation 790,543
  have eq807 (X1 X2 X3 X4 : G) : (X3 ◇ (X2 ◇ X4)) = ((((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)) ◇ X1) ◇ (X2 ◇ X1)) := superpose eq545 eq801 -- forward demodulation 801,545
  have eq808 (X0 X2 X5 : G) : (X0 ◇ X2) = ((X0 ◇ X5) ◇ (X2 ◇ X5)) := superpose eq735 eq805 -- forward demodulation 805,735
  have eq809 (X1 X2 X3 X4 : G) : (X3 ◇ (X2 ◇ X4)) = (((X3 ◇ ((X3 ◇ X3) ◇ X4)) ◇ X1) ◇ (X2 ◇ X1)) := superpose eq545 eq807 -- forward demodulation 807,545
  have eq810 (X2 X3 X4 : G) : (X3 ◇ (X2 ◇ X4)) = ((X3 ◇ ((X3 ◇ X3) ◇ X4)) ◇ X2) := superpose eq808 eq809 -- forward demodulation 809,808
  have eq834 (X0 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ (((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X3) ◇ X2)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ (((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X3) ◇ X2)) ◇ sK1) ◇ sK2))) := superpose eq67 eq457 -- superposition 457,67
  have eq874 (X0 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X3) ◇ X2)) ◇ sK0) ◇ ((X0 ◇ (((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X3) ◇ X2)) ◇ sK1))) := superpose eq808 eq834 -- forward demodulation 834,808
  have eq981 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X6 ◇ X6) ◇ (((X1 ◇ X1) ◇ X3) ◇ X1)) ◇ X6) = (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X3)))) ◇ ((((((X6 ◇ X6) ◇ (((X1 ◇ X1) ◇ X3) ◇ X1)) ◇ X6) ◇ X7) ◇ ((((X6 ◇ X6) ◇ (((X1 ◇ X1) ◇ X3) ◇ X1)) ◇ X6) ◇ X7)) ◇ ((X5 ◇ X5) ◇ (X6 ◇ X2)))) := superpose eq8 eq203 -- superposition 203,8
  have eq1064 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X4) ◇ X5))) = (((X6 ◇ X6) ◇ X0) ◇ (((((X7 ◇ X7) ◇ (X4 ◇ X0)) ◇ ((X7 ◇ X7) ◇ (X4 ◇ X0))) ◇ (((X2 ◇ X2) ◇ X5) ◇ X2)) ◇ ((X7 ◇ X7) ◇ (X4 ◇ X0)))) := superpose eq203 eq8 -- superposition 8,203
  have eq1080 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X4) ◇ X5))) = (((X6 ◇ X6) ◇ X0) ◇ ((((X0 ◇ X4) ◇ (X0 ◇ X4)) ◇ (((X2 ◇ X2) ◇ X5) ◇ X2)) ◇ (X0 ◇ X4))) := superpose eq545 eq1064 -- forward demodulation 1064,545
  have eq1155 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X6 ◇ X6) ◇ (((X1 ◇ X1) ◇ X3) ◇ X1)) ◇ X6) = (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X3)))) ◇ ((X6 ◇ X2) ◇ (X5 ◇ X5))) := superpose eq545 eq981 -- forward demodulation 981,545
  have eq1167 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X4) ◇ X5))) = (((X6 ◇ X6) ◇ X0) ◇ ((X2 ◇ ((X2 ◇ X2) ◇ X5)) ◇ (X0 ◇ X4))) := superpose eq545 eq1080 -- forward demodulation 1080,545
  have eq1221 (X0 X1 X2 X3 X4 X6 : G) : (((X6 ◇ X6) ◇ (((X1 ◇ X1) ◇ X3) ◇ X1)) ◇ X6) = (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X3)))) ◇ (X6 ◇ X2)) := superpose eq543 eq1155 -- forward demodulation 1155,543
  have eq1232 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X4) ◇ X5))) = (((X6 ◇ X6) ◇ X0) ◇ (X2 ◇ ((X0 ◇ X4) ◇ X5))) := superpose eq810 eq1167 -- forward demodulation 1167,810
  have eq1264 (X0 X1 X2 X3 X6 : G) : (((X6 ◇ X6) ◇ (((X1 ◇ X1) ◇ X3) ◇ X1)) ◇ X6) = (((X1 ◇ (X2 ◇ X3)) ◇ (X0 ◇ X0)) ◇ (X6 ◇ X2)) := superpose eq545 eq1221 -- forward demodulation 1221,545
  have eq1272 (X0 X2 X3 X4 X5 X6 : G) : (((X6 ◇ X6) ◇ X0) ◇ (X2 ◇ ((X0 ◇ X4) ◇ X5))) = (((((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X4) ◇ X5) ◇ X2) := superpose eq545 eq1232 -- forward demodulation 1232,545
  have eq1287 (X1 X2 X3 X6 : G) : (((X6 ◇ X6) ◇ (((X1 ◇ X1) ◇ X3) ◇ X1)) ◇ X6) = ((X1 ◇ (X2 ◇ X3)) ◇ (X6 ◇ X2)) := superpose eq543 eq1264 -- forward demodulation 1264,543
  have eq1291 (X0 X2 X4 X5 X6 : G) : (((X6 ◇ X6) ◇ X0) ◇ (X2 ◇ ((X0 ◇ X4) ◇ X5))) = ((((X0 ◇ X0) ◇ X4) ◇ X5) ◇ X2) := superpose eq808 eq1272 -- forward demodulation 1272,808
  have eq1300 (X1 X2 X3 X6 : G) : ((X1 ◇ ((X1 ◇ X1) ◇ X3)) ◇ X6) = ((X1 ◇ (X2 ◇ X3)) ◇ (X6 ◇ X2)) := superpose eq545 eq1287 -- forward demodulation 1287,545
  have eq1307 (X1 X2 X3 X6 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ (X6 ◇ X2)) = (X1 ◇ (X6 ◇ X3)) := superpose eq810 eq1300 -- forward demodulation 1300,810
  have eq1382 (X0 X1 X2 X3 : G) : ((((X3 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1))) ◇ ((X3 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1)))) ◇ X0) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq9 eq204 -- superposition 204,9
  have eq1417 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X4 ◇ X4) ◇ (((((X2 ◇ (X5 ◇ X3)) ◇ X6) ◇ ((X2 ◇ (X5 ◇ X3)) ◇ X6)) ◇ X7) ◇ (X0 ◇ (X7 ◇ (X2 ◇ (X5 ◇ X3)))))) = (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ X2) ◇ X0)) ◇ X5) := superpose eq204 eq12 -- superposition 12,204
  have eq1422 (X0 X2 X3 X4 X5 X6 X7 : G) : ((X4 ◇ X4) ◇ (((((X2 ◇ (X5 ◇ X3)) ◇ X6) ◇ ((X2 ◇ (X5 ◇ X3)) ◇ X6)) ◇ X7) ◇ (X0 ◇ (X7 ◇ (X2 ◇ (X5 ◇ X3)))))) = ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X5) := superpose eq545 eq1417 -- forward demodulation 1417,545
  have eq1448 (X0 X1 X3 : G) : ((((X3 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1))) ◇ ((X3 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1)))) ◇ X0) = ((X1 ◇ (X0 ◇ X0)) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq545 eq1382 -- forward demodulation 1382,545
  have eq1516 (X0 X2 X3 X5 X6 X7 : G) : ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X5) = ((X0 ◇ (X7 ◇ (X2 ◇ (X5 ◇ X3)))) ◇ ((((X2 ◇ (X5 ◇ X3)) ◇ X6) ◇ ((X2 ◇ (X5 ◇ X3)) ◇ X6)) ◇ X7)) := superpose eq545 eq1422 -- forward demodulation 1422,545
  have eq1540 (X0 X1 X3 : G) : ((((X3 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1))) ◇ ((X3 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1)))) ◇ X0) = (X1 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq543 eq1448 -- forward demodulation 1448,543
  have eq1605 (X0 X2 X3 X5 X6 : G) : ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X5) = (X0 ◇ ((((X2 ◇ (X5 ◇ X3)) ◇ X6) ◇ ((X2 ◇ (X5 ◇ X3)) ◇ X6)) ◇ (X2 ◇ (X5 ◇ X3)))) := superpose eq1307 eq1516 -- forward demodulation 1516,1307
  have eq1621 (X0 X1 X3 : G) : ((X3 ◇ X3) ◇ X0) = (X1 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq735 eq1540 -- forward demodulation 1540,735
  have eq1668 (X0 X2 X3 X5 : G) : ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X5) = (X0 ◇ ((X5 ◇ X3) ◇ X2)) := superpose eq545 eq1605 -- forward demodulation 1605,545
  have eq1806 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X2 ◇ X2) ◇ X3) ◇ ((((X0 ◇ X0) ◇ X1) ◇ X0) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (X3 ◇ X1))))) ◇ sK0) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((((X0 ◇ X0) ◇ X1) ◇ X0) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (X3 ◇ X1))))) ◇ sK1))) := superpose eq9 eq874 -- superposition 874,9
  have eq1843 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X2 ◇ X2) ◇ X3) ◇ ((((X0 ◇ X0) ◇ X1) ◇ X0) ◇ ((X3 ◇ X1) ◇ X0))) ◇ sK0) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((((X0 ◇ X0) ◇ X1) ◇ X0) ◇ ((X3 ◇ X1) ◇ X0))) ◇ sK1))) := superpose eq545 eq1806 -- forward demodulation 1806,545
  have eq1890 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X3 ◇ X3) ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0)) ◇ sK0) ◇ (((((X3 ◇ X3) ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0)) ◇ sK1))) := superpose eq1291 eq1843 -- forward demodulation 1843,1291
  have eq1925 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X3 ◇ X3) ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0)) ◇ sK0) ◇ ((((X3 ◇ X3) ◇ X1) ◇ X0) ◇ ((sK1 ◇ X1) ◇ X0)))) := superpose eq1668 eq1890 -- forward demodulation 1890,1668
  have eq1954 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X3 ◇ X3) ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0)) ◇ sK0) ◇ (((X3 ◇ X3) ◇ X1) ◇ (sK1 ◇ X1)))) := superpose eq808 eq1925 -- forward demodulation 1925,808
  have eq1974 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X3 ◇ X3) ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0)) ◇ sK0) ◇ ((X3 ◇ X3) ◇ sK1))) := superpose eq808 eq1954 -- forward demodulation 1954,808
  have eq1985 (X0 X1 X3 : G) : sK0 ≠ ((X3 ◇ X3) ◇ (((((X3 ◇ X3) ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0)) ◇ sK0)) := superpose eq1621 eq1974 -- forward demodulation 1974,1621
  have eq1992 (X0 X1 X3 : G) : sK0 ≠ (sK0 ◇ ((((X3 ◇ X3) ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0))) := superpose eq545 eq1985 -- forward demodulation 1985,545
  have eq1996 (X0 X1 X3 : G) : sK0 ≠ (sK0 ◇ (((X3 ◇ X3) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq808 eq1992 -- forward demodulation 1992,808
  have eq1998 (X3 : G) : sK0 ≠ (sK0 ◇ (X3 ◇ X3)) := superpose eq735 eq1996 -- forward demodulation 1996,735
  subsumption eq1998 eq543

theorem Equation42323216_implies_Equation102402594 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation102402594 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation102402761_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation102402761 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X3))) ◇ (((X3 ◇ X3) ◇ X3) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ X5))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((((((X5 ◇ X5) ◇ X5) ◇ X4) ◇ (((X5 ◇ X5) ◇ X5) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X5) ◇ X4)) ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ X4) = (((X1 ◇ X1) ◇ X0) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ X4))))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ ((X0 ◇ X0) ◇ X2)) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (X4 ◇ (X3 ◇ (X0 ◇ X2))))) ◇ X0) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq17 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ X1))) = X2 := superpose eq10 eq6 -- superposition 6,10
  have eq19 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1))) := superpose eq10 eq6 -- superposition 6,10
  have eq24 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((((((X3 ◇ X3) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3))) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3))) ◇ X2)) = X0 := superpose eq10 eq6 -- superposition 6,10
  have eq25 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2)) = X0 := superpose eq6 eq24 -- forward demodulation 24,6
  have eq28 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq10 eq19 -- forward demodulation 19,10
  have eq80 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq28 eq10 -- superposition 10,28
  have eq84 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq28 eq7 -- superposition 7,28
  have eq156 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (((X0 ◇ X0) ◇ X0) ◇ ((((X2 ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X2 ◇ ((X1 ◇ X1) ◇ X0))) ◇ (X2 ◇ ((X1 ◇ X1) ◇ X0))) ◇ ((X2 ◇ X2) ◇ X2))) := superpose eq9 eq6 -- superposition 6,9
  have eq163 (X0 X1 X3 : G) : (X3 ◇ X3) = (((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) := superpose eq25 eq156 -- forward demodulation 156,25
  have eq217 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2))))) = X1 := superpose eq28 eq11 -- superposition 11,28
  have eq260 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X1)) = X1 := superpose eq10 eq217 -- forward demodulation 217,10
  have eq310 (X0 X1 X2 X3 : G) : (X1 ◇ (X3 ◇ X0)) = (((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1)) ◇ X3) := superpose eq80 eq12 -- superposition 12,80
  have eq378 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ X0) = (((X5 ◇ X5) ◇ (X6 ◇ (X4 ◇ X4))) ◇ ((((((X3 ◇ X3) ◇ X3) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ (((X4 ◇ X4) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)))))) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ (((X4 ◇ X4) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4))))))) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ (((X4 ◇ X4) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4))))))) ◇ X6)) := superpose eq11 eq8 -- superposition 8,11
  have eq429 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (X0 ◇ X0)))) = (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ X5)) := superpose eq80 eq8 -- superposition 8,80
  have eq436 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0))) = (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X5)) := superpose eq80 eq8 -- superposition 8,80
  have eq573 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0))) = (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ (X0 ◇ X5)) := superpose eq260 eq436 -- forward demodulation 436,260
  have eq578 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (X0 ◇ X0)))) = (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ (X2 ◇ X5)) := superpose eq260 eq429 -- forward demodulation 429,260
  have eq621 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ X0) = (((X5 ◇ X5) ◇ (X6 ◇ (X4 ◇ X4))) ◇ (((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ (((X4 ◇ X4) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4))))) ◇ (X6 ◇ X3))) := superpose eq310 eq378 -- forward demodulation 378,310
  have eq663 (X0 X3 X4 X5 : G) : (X3 ◇ X0) = (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ (X0 ◇ X5)) := superpose eq260 eq573 -- forward demodulation 573,260
  have eq666 (X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ (X2 ◇ X5)) = ((X1 ◇ X1) ◇ (X2 ◇ X3)) := superpose eq80 eq578 -- forward demodulation 578,80
  have eq687 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ X0) = (((X5 ◇ X5) ◇ (X6 ◇ (X4 ◇ X4))) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X6 ◇ X3))) := superpose eq10 eq621 -- forward demodulation 621,10
  have eq704 (X1 X2 X3 : G) : (X3 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X3)) := superpose eq663 eq666 -- forward demodulation 666,663
  have eq709 (X0 X1 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ X0) = (((X5 ◇ X5) ◇ (X6 ◇ (X4 ◇ X4))) ◇ (X0 ◇ X6)) := superpose eq663 eq687 -- forward demodulation 687,663
  have eq719 (X0 X1 X4 : G) : ((X1 ◇ X1) ◇ X0) = ((X4 ◇ X4) ◇ X0) := superpose eq663 eq709 -- forward demodulation 709,663
  have eq948 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq719 eq84 -- superposition 84,719
  have eq1224 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ (X0 ◇ X5)) = ((X1 ◇ X1) ◇ ((X0 ◇ X2) ◇ (X3 ◇ X2))) := superpose eq17 eq8 -- superposition 8,17
  have eq1234 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X4) ◇ (X0 ◇ X4))))) = (((X5 ◇ X5) ◇ (X6 ◇ X3)) ◇ ((((X0 ◇ X2) ◇ (X0 ◇ X2)) ◇ (X0 ◇ X2)) ◇ X6)) := superpose eq17 eq8 -- superposition 8,17
  have eq1298 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X4) ◇ (X0 ◇ X4))))) = (X3 ◇ (((X0 ◇ X2) ◇ (X0 ◇ X2)) ◇ (X0 ◇ X2))) := superpose eq663 eq1234 -- forward demodulation 1234,663
  have eq1305 (X0 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ (X0 ◇ X5)) = ((X3 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq704 eq1224 -- forward demodulation 1224,704
  have eq1352 (X0 X1 X2 X3 X4 : G) : (X3 ◇ (X2 ◇ X0)) = ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X4) ◇ (X0 ◇ X4))))) := superpose eq704 eq1298 -- forward demodulation 1298,704
  have eq1354 (X0 X2 X3 : G) : (X3 ◇ X0) = ((X3 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq663 eq1305 -- forward demodulation 1305,663
  have eq1377 (X0 X2 X3 X4 : G) : (X3 ◇ (X2 ◇ X0)) = ((X3 ◇ (((X4 ◇ X4) ◇ X4) ◇ (X0 ◇ X4))) ◇ X2) := superpose eq704 eq1352 -- forward demodulation 1352,704
  have eq1387 (X0 X2 X3 X4 : G) : (X3 ◇ (X2 ◇ X0)) = ((X3 ◇ ((X4 ◇ X4) ◇ X0)) ◇ X2) := superpose eq1354 eq1377 -- forward demodulation 1377,1354
  have eq2181 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ sK1) ◇ sK2))) := superpose eq163 eq948 -- superposition 948,163
  have eq2184 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)))) = (((X5 ◇ X5) ◇ (X6 ◇ X4)) ◇ ((((((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X4) ◇ X3) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X4) ◇ X3)) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X4) ◇ X3)) ◇ X6)) := superpose eq163 eq8 -- superposition 8,163
  have eq2292 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)))) = (X4 ◇ (((((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X4) ◇ X3) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X4) ◇ X3)) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X4) ◇ X3))) := superpose eq663 eq2184 -- forward demodulation 2184,663
  have eq2295 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ sK1))) := superpose eq1354 eq2181 -- forward demodulation 2181,1354
  have eq2416 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)))) = (X4 ◇ (X3 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X4))) := superpose eq704 eq2292 -- forward demodulation 2292,704
  have eq2419 (X0 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK1 ◇ X0)))) := superpose eq1387 eq2295 -- forward demodulation 2295,1387
  have eq2501 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)))) = (X4 ◇ (X3 ◇ (((X0 ◇ X0) ◇ X0) ◇ (X4 ◇ X0)))) := superpose eq1387 eq2416 -- forward demodulation 2416,1387
  have eq2503 (X0 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq1354 eq2419 -- forward demodulation 2419,1354
  have eq2546 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)))) = (X4 ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) := superpose eq1354 eq2501 -- forward demodulation 2501,1354
  have eq2566 (X0 X1 X3 X4 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X3) = (X4 ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) := superpose eq704 eq2546 -- forward demodulation 2546,704
  have eq2575 (X0 X3 X4 : G) : (((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ X0)) = (X4 ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) := superpose eq1387 eq2566 -- forward demodulation 2566,1387
  have eq2578 (X0 X3 X4 : G) : ((X0 ◇ X0) ◇ X3) = (X4 ◇ (X3 ◇ ((X0 ◇ X0) ◇ X4))) := superpose eq1354 eq2575 -- forward demodulation 2575,1354
  have eq2583 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ ((X2 ◇ X2) ◇ sK1))) := superpose eq719 eq2503 -- superposition 2503,719
  have eq2610 (X0 X1 X2 : G) : sK0 ≠ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0)) := superpose eq2578 eq2583 -- forward demodulation 2583,2578
  have eq2614 (X0 X1 : G) : sK0 ≠ (sK0 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq704 eq2610 -- forward demodulation 2610,704
  have eq2617 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq704 eq2614 -- forward demodulation 2614,704
  subsumption eq2617 eq80

theorem Equation42323216_implies_Equation102402761 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation102402761 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation102402975_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation102402975 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X3))) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ X5))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (((X7 ◇ X7) ◇ (((X6 ◇ X6) ◇ X5) ◇ X4)) ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X5 ◇ X5) ◇ X4) = (((X1 ◇ X1) ◇ X0) ◇ (((X6 ◇ X6) ◇ X3) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ X4))))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 : G) : (X0 ◇ (((X3 ◇ X3) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ X4) ◇ (X5 ◇ (X4 ◇ (X0 ◇ X3))))) ◇ X0) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq17 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ X4))) ◇ X0)) = X1 := superpose eq6 eq10 -- superposition 10,6
  have eq21 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ X2))) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq23 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((X0 ◇ X0) ◇ (((X4 ◇ X4) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq10 eq6 -- superposition 6,10
  have eq31 (X0 X3 : G) : (X0 ◇ X0) = (X3 ◇ X3) := superpose eq10 eq23 -- forward demodulation 23,10
  have eq33 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq21 eq17 -- forward demodulation 17,21
  have eq111 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq31 eq7 -- superposition 7,31
  have eq177 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ X0)) ◇ (X5 ◇ X5)) = X0 := superpose eq10 eq12 -- superposition 12,10
  have eq180 (X0 X1 X2 X3 X4 X5 : G) : (X4 ◇ (X5 ◇ X3)) = (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ X4) ◇ (X0 ◇ X0))) ◇ X5) := superpose eq31 eq12 -- superposition 12,31
  have eq195 (X1 X2 X3 X4 X5 : G) : (X4 ◇ (X5 ◇ X3)) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4)) ◇ X5) := superpose eq33 eq180 -- forward demodulation 180,33
  have eq197 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ X0)) = X0 := superpose eq33 eq177 -- forward demodulation 177,33
  have eq293 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ (X3 ◇ (X1 ◇ sK0))))) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq9 eq111 -- superposition 111,9
  have eq458 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 : G) : (((X9 ◇ X9) ◇ (X10 ◇ X7)) ◇ (((X11 ◇ X11) ◇ (((X12 ◇ X12) ◇ X8) ◇ X6)) ◇ X10)) = ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X2 ◇ X5))) ◇ X1)) ◇ (X6 ◇ (X7 ◇ X8))) := superpose eq8 eq8 -- superposition 8,8
  have eq466 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X6 ◇ X6) ◇ (X7 ◇ X0)) ◇ (((X8 ◇ X8) ◇ (((X9 ◇ X9) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4))) ◇ X2)) ◇ X7)) := superpose eq10 eq8 -- superposition 8,10
  have eq528 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5))))) = (((X7 ◇ X7) ◇ (X8 ◇ X3)) ◇ (((X9 ◇ X9) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X8)) := superpose eq10 eq8 -- superposition 8,10
  have eq538 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4)) ◇ (X6 ◇ X1))) = (((X7 ◇ X7) ◇ (X8 ◇ X6)) ◇ (((X9 ◇ X9) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X8)) := superpose eq10 eq8 -- superposition 8,10
  have eq741 (X0 X1 X6 X7 X8 X9 : G) : (X6 ◇ X1) = (((X7 ◇ X7) ◇ (X8 ◇ X6)) ◇ (((X9 ◇ X9) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X8)) := superpose eq197 eq538 -- forward demodulation 538,197
  have eq747 (X0 X1 X2 X3 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X3)) = (((X7 ◇ X7) ◇ (X8 ◇ X3)) ◇ (((X9 ◇ X9) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X8)) := superpose eq10 eq528 -- forward demodulation 528,10
  have eq799 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X6 ◇ X6) ◇ (X7 ◇ X0)) ◇ (X2 ◇ (X7 ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4))))) := superpose eq195 eq466 -- forward demodulation 466,195
  have eq807 (X0 X1 X2 X5 X6 X7 X8 X9 X10 X11 X12 : G) : (((X9 ◇ X9) ◇ (X10 ◇ X7)) ◇ (((X11 ◇ X11) ◇ (((X12 ◇ X12) ◇ X8) ◇ X6)) ◇ X10)) = ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X2 ◇ X5) ◇ (X1 ◇ X5))) ◇ (X6 ◇ (X7 ◇ X8))) := superpose eq195 eq458 -- forward demodulation 458,195
  have eq835 (X1 X2 X3 : G) : (X3 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X3)) := superpose eq741 eq747 -- forward demodulation 747,741
  have eq856 (X0 X1 X2 X6 X7 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X6 ◇ X6) ◇ (X7 ◇ X0)) ◇ (X2 ◇ X7)) := superpose eq10 eq799 -- forward demodulation 799,10
  have eq861 (X0 X1 X2 X5 X6 X7 X8 X9 X10 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X2 ◇ X5) ◇ (X1 ◇ X5))) ◇ (X6 ◇ (X7 ◇ X8))) = (((X9 ◇ X9) ◇ (X10 ◇ X7)) ◇ (X6 ◇ (X10 ◇ X8))) := superpose eq195 eq807 -- forward demodulation 807,195
  have eq878 (X0 X1 X2 X7 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ X7) ◇ (X2 ◇ X7)) := superpose eq835 eq856 -- forward demodulation 856,835
  have eq881 (X0 X1 X2 X5 X6 X7 X8 X10 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X2 ◇ X5) ◇ (X1 ◇ X5))) ◇ (X6 ◇ (X7 ◇ X8))) = ((X7 ◇ X10) ◇ (X6 ◇ (X10 ◇ X8))) := superpose eq835 eq861 -- forward demodulation 861,835
  have eq897 (X0 X2 X7 : G) : (X0 ◇ X2) = ((X0 ◇ X7) ◇ (X2 ◇ X7)) := superpose eq835 eq878 -- forward demodulation 878,835
  have eq900 (X1 X2 X5 X6 X7 X8 X10 : G) : ((X7 ◇ X10) ◇ (X6 ◇ (X10 ◇ X8))) = (((X2 ◇ X1) ◇ ((X2 ◇ X5) ◇ (X1 ◇ X5))) ◇ (X6 ◇ (X7 ◇ X8))) := superpose eq835 eq881 -- forward demodulation 881,835
  have eq908 (X1 X2 X6 X7 X8 X10 : G) : ((X7 ◇ X10) ◇ (X6 ◇ (X10 ◇ X8))) = (((X2 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X6 ◇ (X7 ◇ X8))) := superpose eq897 eq900 -- forward demodulation 900,897
  have eq915 (X6 X7 X8 X10 : G) : ((X7 ◇ X10) ◇ (X6 ◇ (X10 ◇ X8))) = ((X7 ◇ X8) ◇ X6) := superpose eq835 eq908 -- forward demodulation 908,835
  have eq1342 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4)) ◇ X5)) = ((X6 ◇ X6) ◇ (X4 ◇ (X5 ◇ X3))) := superpose eq33 eq8 -- superposition 8,33
  have eq1371 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ ((X3 ◇ X3) ◇ (X2 ◇ sK0))))) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq33 eq293 -- superposition 293,33
  have eq1421 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ ((X3 ◇ X3) ◇ (X2 ◇ sK0))))) ◇ ((X5 ◇ X5) ◇ sK1))) := superpose eq897 eq1371 -- forward demodulation 1371,897
  have eq1443 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4)) ◇ X5)) = ((X5 ◇ X3) ◇ X4) := superpose eq835 eq1342 -- forward demodulation 1342,835
  have eq1456 (X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X2 ◇ sK0)) ◇ (X4 ◇ X4))) ◇ ((X5 ◇ X5) ◇ sK1))) := superpose eq835 eq1421 -- forward demodulation 1421,835
  have eq1471 (X1 X2 X3 X4 X5 : G) : ((X5 ◇ X3) ◇ X4) = (X5 ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4))) := superpose eq835 eq1443 -- forward demodulation 1443,835
  have eq1478 (X1 X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X3) ◇ (X2 ◇ sK0))) ◇ ((X5 ◇ X5) ◇ sK1))) := superpose eq33 eq1456 -- forward demodulation 1456,33
  have eq1488 (X2 X3 X4 X5 : G) : ((X5 ◇ X3) ◇ X4) = (X5 ◇ (X4 ◇ ((X2 ◇ X2) ◇ X3))) := superpose eq835 eq1471 -- forward demodulation 1471,835
  have eq1493 (X1 X3 X5 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ (X3 ◇ X3)) ◇ ((X5 ◇ X5) ◇ sK1))) := superpose eq915 eq1478 -- forward demodulation 1478,915
  have eq1501 (X1 X3 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X1 ◇ X1) ◇ sK0) ◇ (X3 ◇ X3))) := superpose eq1488 eq1493 -- forward demodulation 1493,1488
  have eq1504 (X1 X3 : G) : sK0 ≠ ((X3 ◇ X3) ◇ ((X1 ◇ X1) ◇ sK0)) := superpose eq835 eq1501 -- forward demodulation 1501,835
  have eq1505 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq835 eq1504 -- forward demodulation 1504,835
  subsumption eq1505 eq33

theorem Equation42323216_implies_Equation102402975 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation102402975 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation42323216_implies_Equation90263396
#print axioms HNAllLaws.Equation42323216_implies_Equation90271271
#print axioms HNAllLaws.Equation42323216_implies_Equation90276806
#print axioms HNAllLaws.Equation90290863_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation90290863
#print axioms HNAllLaws.Equation102398486_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation102398486
#print axioms HNAllLaws.Equation42323216_implies_Equation102401815
#print axioms HNAllLaws.Equation102402260_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation102402260
#print axioms HNAllLaws.Equation102402594_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation102402594
#print axioms HNAllLaws.Equation102402761_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation102402761
#print axioms HNAllLaws.Equation102402975_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation102402975
