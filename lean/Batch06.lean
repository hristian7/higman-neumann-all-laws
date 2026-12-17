import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation42323216_implies_Equation69581778 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation69581778 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation69581832_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation69581832 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X3) ◇ X2)) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ (X0 ◇ X2)) ◇ (X4 ◇ ((X0 ◇ (((X5 ◇ X5) ◇ X5) ◇ X4)) ◇ X5))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = ((X1 ◇ X1) ◇ (((X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X3 ◇ X3) ◇ X3))) ◇ X2) ◇ (X0 ◇ X3))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : ((((X3 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X4) ◇ X3)) ◇ X4)) ◇ (X3 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X4) ◇ X3)) ◇ X4))) ◇ (X3 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X4) ◇ X3)) ◇ X4))) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6 eq10 -- forward demodulation 10,6
  have eq14 (X0 X1 X2 X3 : G) : ((X1 ◇ X0) ◇ (X2 ◇ X2)) = ((X3 ◇ X3) ◇ (X0 ◇ X1)) := superpose eq11 eq11 -- superposition 11,11
  have eq16 (X0 X1 X2 : G) : (((X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ X1) ◇ X2) = X0 := superpose eq11 eq6 -- superposition 6,11
  have eq17 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (X3 ◇ ((X4 ◇ ((X0 ◇ X1) ◇ X3)) ◇ (X1 ◇ X0)))) = X4 := superpose eq11 eq6 -- superposition 6,11
  have eq20 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X0 ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X2))))) = X1 := superpose eq11 eq6 -- superposition 6,11
  have eq24 (X0 X1 X2 : G) : ((X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X2))) ◇ X0) = X1 := superpose eq11 eq20 -- forward demodulation 20,11
  have eq27 (X0 X1 X3 X4 : G) : (((X4 ◇ ((X0 ◇ X1) ◇ X3)) ◇ (X1 ◇ X0)) ◇ X3) = X4 := superpose eq11 eq17 -- forward demodulation 17,11
  have eq28 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq11 eq14 -- forward demodulation 14,11
  have eq90 (X0 X6 : G) : (X0 ◇ (X6 ◇ X6)) = X0 := superpose eq8 eq28 -- superposition 28,8
  have eq98 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq28 eq11 -- superposition 11,28
  have eq198 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ ((X4 ◇ (((((((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ (X4 ◇ X5)) ◇ (X6 ◇ X6)) ◇ ((((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ (X4 ◇ X5)) ◇ (X6 ◇ X6))) ◇ ((((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ (X4 ◇ X5)) ◇ (X6 ◇ X6))) ◇ ((X5 ◇ X5) ◇ X5))) ◇ X2)) ◇ (X0 ◇ X0)))) = X3 := superpose eq9 eq8 -- superposition 8,9
  have eq199 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X0)) = (X3 ◇ (((((((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ (X3 ◇ X4)) ◇ (X2 ◇ X2)) ◇ ((((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ (X3 ◇ X4)) ◇ (X2 ◇ X2))) ◇ ((((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ (X3 ◇ X4)) ◇ (X2 ◇ X2))) ◇ ((X4 ◇ X4) ◇ X4))) := superpose eq9 eq6 -- superposition 6,9
  have eq207 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X0)) = (X3 ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ (X3 ◇ X4))) ◇ ((X4 ◇ X4) ◇ X4))) := superpose eq11 eq199 -- forward demodulation 199,11
  have eq208 (X0 X2 X3 X4 X5 X6 : G) : (((X3 ◇ ((X4 ◇ (((((((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ (X4 ◇ X5)) ◇ (X6 ◇ X6)) ◇ ((((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ (X4 ◇ X5)) ◇ (X6 ◇ X6))) ◇ ((((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ (X4 ◇ X5)) ◇ (X6 ◇ X6))) ◇ ((X5 ◇ X5) ◇ X5))) ◇ X2)) ◇ (X0 ◇ X0)) ◇ X2) = X3 := superpose eq11 eq198 -- forward demodulation 198,11
  have eq264 (X0 X1 X3 X4 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X0)) = (X3 ◇ (((X3 ◇ X4) ◇ ((X3 ◇ X4) ◇ (X3 ◇ X4))) ◇ ((X4 ◇ X4) ◇ X4))) := superpose eq11 eq207 -- forward demodulation 207,11
  have eq265 (X2 X3 X4 X5 X6 : G) : ((X3 ◇ ((X4 ◇ (((((((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ (X4 ◇ X5)) ◇ (X6 ◇ X6)) ◇ ((((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ (X4 ◇ X5)) ◇ (X6 ◇ X6))) ◇ ((((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ (X4 ◇ X5)) ◇ (X6 ◇ X6))) ◇ ((X5 ◇ X5) ◇ X5))) ◇ X2)) ◇ X2) = X3 := superpose eq28 eq208 -- forward demodulation 208,28
  have eq307 (X0 X1 X3 X4 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X0)) = (X3 ◇ ((X3 ◇ X4) ◇ ((X4 ◇ X4) ◇ X4))) := superpose eq28 eq264 -- forward demodulation 264,28
  have eq308 (X2 X3 X4 X5 X6 : G) : ((X3 ◇ ((X4 ◇ (((X6 ◇ X6) ◇ (((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ (X4 ◇ X5))) ◇ ((X5 ◇ X5) ◇ X5))) ◇ X2)) ◇ X2) = X3 := superpose eq11 eq265 -- forward demodulation 265,11
  have eq336 (X0 X3 X4 : G) : (X0 ◇ X0) = (X3 ◇ ((X3 ◇ X4) ◇ ((X4 ◇ X4) ◇ X4))) := superpose eq11 eq307 -- forward demodulation 307,11
  have eq337 (X2 X3 X4 X5 : G) : ((X3 ◇ ((X4 ◇ (((X4 ◇ X5) ◇ ((X4 ◇ X5) ◇ (X4 ◇ X5))) ◇ ((X5 ◇ X5) ◇ X5))) ◇ X2)) ◇ X2) = X3 := superpose eq11 eq308 -- forward demodulation 308,11
  have eq348 (X2 X3 X4 X5 : G) : ((X3 ◇ ((X4 ◇ ((X4 ◇ X5) ◇ ((X5 ◇ X5) ◇ X5))) ◇ X2)) ◇ X2) = X3 := superpose eq28 eq337 -- forward demodulation 337,28
  have eq558 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq98 eq7 -- superposition 7,98
  have eq571 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X1) ◇ X2) = (((X0 ◇ X0) ◇ X1) ◇ X2) := superpose eq98 eq16 -- superposition 16,98
  have eq669 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ X2) = (X0 ◇ ((((((X1 ◇ X1) ◇ X1) ◇ X2) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ (X3 ◇ X3))) := superpose eq24 eq16 -- superposition 16,24
  have eq687 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ X2) = (X0 ◇ (((((X1 ◇ X1) ◇ X1) ◇ X2) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2))) := superpose eq28 eq669 -- forward demodulation 669,28
  have eq734 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ X2) = (X0 ◇ (X2 ◇ ((X1 ◇ X1) ◇ X1))) := superpose eq11 eq687 -- forward demodulation 687,11
  have eq779 : sK0 ≠ (sK1 ◇ (((((((sK1 ◇ sK1) ◇ sK1) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2)) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq16 eq558 -- superposition 558,16
  have eq780 : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq571 eq779 -- forward demodulation 779,571
  have eq1032 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq98 eq780 -- superposition 780,98
  have eq1069 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (((((X1 ◇ X2) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3)) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X4 ◇ X4))) = ((X0 ◇ (X2 ◇ X1)) ◇ X3) := superpose eq24 eq27 -- superposition 27,24
  have eq1153 (X0 X1 X2 X3 : G) : ((X0 ◇ (X2 ◇ X1)) ◇ X3) = (X0 ◇ ((((X1 ◇ X2) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3)) ◇ ((X1 ◇ X2) ◇ X3))) := superpose eq28 eq1069 -- forward demodulation 1069,28
  have eq1189 (X0 X1 X2 X3 : G) : ((X0 ◇ (X2 ◇ X1)) ◇ X3) = (X0 ◇ (X3 ◇ (X1 ◇ X2))) := superpose eq11 eq1153 -- forward demodulation 1153,11
  have eq1299 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ ((X0 ◇ X1) ◇ ((X1 ◇ X1) ◇ X1))) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq336 eq1032 -- superposition 1032,336
  have eq1374 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (sK0 ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ X1)))) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq1189 eq1299 -- forward demodulation 1299,1189
  have eq1460 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ (sK2 ◇ ((((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ X1)) ◇ sK0))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq1189 eq1374 -- forward demodulation 1374,1189
  have eq1522 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ ((((sK1 ◇ sK1) ◇ sK1) ◇ sK2) ◇ (((((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ X1)) ◇ sK0) ◇ sK2)))) := superpose eq1189 eq1460 -- forward demodulation 1460,1189
  have eq1565 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ ((((sK1 ◇ sK1) ◇ sK1) ◇ sK2) ◇ ((((X1 ◇ X1) ◇ X1) ◇ (sK0 ◇ (X1 ◇ X0))) ◇ sK2)))) := superpose eq1189 eq1522 -- forward demodulation 1522,1189
  have eq1596 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ ((((sK1 ◇ sK1) ◇ sK1) ◇ sK2) ◇ (((X1 ◇ X1) ◇ X1) ◇ (sK2 ◇ ((X1 ◇ X0) ◇ sK0)))))) := superpose eq1189 eq1565 -- forward demodulation 1565,1189
  have eq3218 (X0 X1 X2 : G) : ((X1 ◇ X0) ◇ ((((X0 ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X0 ◇ X2) ◇ ((X2 ◇ X2) ◇ X2))) ◇ ((X0 ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)))) = X1 := superpose eq348 eq348 -- superposition 348,348
  have eq3394 (X0 X1 X2 : G) : ((X1 ◇ X0) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X2))) = X1 := superpose eq11 eq3218 -- forward demodulation 3218,11
  have eq3958 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ ((X1 ◇ X2) ◇ ((X2 ◇ X2) ◇ X2))) ◇ sK0) ◇ ((((sK1 ◇ sK1) ◇ sK1) ◇ sK2) ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK2 ◇ X0))))) := superpose eq348 eq1596 -- superposition 1596,348
  have eq3961 (X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ ((X1 ◇ X2) ◇ ((X2 ◇ X2) ◇ X2))) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq3394 eq3958 -- forward demodulation 3958,3394
  have eq3997 (X1 X2 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X1 ◇ ((X1 ◇ X2) ◇ ((X2 ◇ X2) ◇ X2))) ◇ sK0)) := superpose eq734 eq3961 -- forward demodulation 3961,734
  have eq4030 (X1 X2 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ ((X1 ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)))) := superpose eq11 eq3997 -- forward demodulation 3997,11
  have eq4057 (X1 X2 : G) : sK0 ≠ (sK0 ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2))) := superpose eq734 eq4030 -- forward demodulation 4030,734
  subsumption eq4057 eq90

theorem Equation42323216_implies_Equation69581832 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation69581832 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation69581861_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation69581861 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ X2)) ◇ X4))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ (X0 ◇ X2)) ◇ (X5 ◇ ((X0 ◇ (((X6 ◇ X6) ◇ X7) ◇ X5)) ◇ X7))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ X2)) ◇ X4)) ◇ ((X5 ◇ X0) ◇ (X6 ◇ X6)))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X3 ◇ X3) ◇ (X4 ◇ ((X0 ◇ (((X5 ◇ X5) ◇ X6) ◇ X4)) ◇ X6))) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6 eq11 -- forward demodulation 11,6
  have eq15 (X0 X1 X2 X3 : G) : ((X1 ◇ X0) ◇ (X2 ◇ X2)) = ((X3 ◇ X3) ◇ (X0 ◇ X1)) := superpose eq12 eq12 -- superposition 12,12
  have eq18 (X0 X1 X2 X3 : G) : (((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ X2) ◇ X3) = X0 := superpose eq12 eq6 -- superposition 6,12
  have eq30 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq12 eq15 -- forward demodulation 15,12
  have eq100 (X0 X7 : G) : (X0 ◇ (X7 ◇ X7)) = X0 := superpose eq8 eq30 -- superposition 30,8
  have eq108 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq30 eq12 -- superposition 12,30
  have eq161 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ ((X9 ◇ (((X3 ◇ X3) ◇ (X4 ◇ ((X0 ◇ (X5 ◇ X4)) ◇ (X6 ◇ ((X5 ◇ (((X7 ◇ X7) ◇ X8) ◇ X6)) ◇ X8))))) ◇ X2)) ◇ (X10 ◇ X10)))) = X9 := superpose eq8 eq9 -- superposition 9,8
  have eq220 (X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (((X9 ◇ (((X3 ◇ X3) ◇ (X4 ◇ ((X0 ◇ (X5 ◇ X4)) ◇ (X6 ◇ ((X5 ◇ (((X7 ◇ X7) ◇ X8) ◇ X6)) ◇ X8))))) ◇ X2)) ◇ (X10 ◇ X10)) ◇ (X2 ◇ X0)) = X9 := superpose eq12 eq161 -- forward demodulation 161,12
  have eq259 (X0 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X9 ◇ (((X3 ◇ X3) ◇ (X4 ◇ ((X0 ◇ (X5 ◇ X4)) ◇ (X6 ◇ ((X5 ◇ (((X7 ◇ X7) ◇ X8) ◇ X6)) ◇ X8))))) ◇ X2)) ◇ (X2 ◇ X0)) = X9 := superpose eq30 eq220 -- forward demodulation 220,30
  have eq290 (X0 X2 X9 : G) : ((X9 ◇ (X0 ◇ X2)) ◇ (X2 ◇ X0)) = X9 := superpose eq8 eq259 -- forward demodulation 259,8
  have eq836 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq108 eq7 -- superposition 7,108
  have eq994 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (X2 ◇ ((X3 ◇ X3) ◇ X4))) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X4))) := superpose eq290 eq6 -- superposition 6,290
  have eq996 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ (X2 ◇ X3)) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X4 ◇ ((X3 ◇ (((X5 ◇ X5) ◇ X6) ◇ X4)) ◇ X6))))) := superpose eq290 eq8 -- superposition 8,290
  have eq1006 (X0 X2 X3 X4 X5 X6 : G) : (X0 ◇ (X2 ◇ X3)) = ((X0 ◇ (X4 ◇ ((X3 ◇ (((X5 ◇ X5) ◇ X6) ◇ X4)) ◇ X6))) ◇ X2) := superpose eq12 eq996 -- forward demodulation 996,12
  have eq1008 (X0 X2 X3 X4 : G) : (X0 ◇ (X2 ◇ ((X3 ◇ X3) ◇ X4))) = ((X0 ◇ X4) ◇ X2) := superpose eq12 eq994 -- forward demodulation 994,12
  have eq1117 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ X7) = (((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ (((X4 ◇ X4) ◇ X5) ◇ X2)) ◇ X5)) ◇ ((X0 ◇ X3) ◇ (X6 ◇ X6)))) ◇ X7) := superpose eq9 eq18 -- superposition 18,9
  have eq1130 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ ((((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK0) ◇ sK2)) ◇ sK1) ◇ sK2))) := superpose eq18 eq836 -- superposition 836,18
  have eq1175 (X0 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ X7) = ((((X0 ◇ X3) ◇ (X6 ◇ X6)) ◇ (X2 ◇ ((X3 ◇ (((X4 ◇ X4) ◇ X5) ◇ X2)) ◇ X5))) ◇ X7) := superpose eq12 eq1117 -- forward demodulation 1117,12
  have eq1212 (X0 X3 X6 X7 : G) : (X0 ◇ X7) = (((X0 ◇ X3) ◇ (X6 ◇ X6)) ◇ (X7 ◇ X3)) := superpose eq1006 eq1175 -- forward demodulation 1175,1006
  have eq1225 (X0 X3 X7 : G) : (X0 ◇ X7) = ((X0 ◇ X3) ◇ (X7 ◇ X3)) := superpose eq30 eq1212 -- forward demodulation 1212,30
  have eq1237 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq108 eq1130 -- superposition 1130,108
  have eq1240 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq1225 eq1237 -- forward demodulation 1237,1225
  have eq1244 (X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X1 ◇ X1) ◇ sK0)) := superpose eq1008 eq1240 -- forward demodulation 1240,1008
  have eq1248 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq12 eq1244 -- forward demodulation 1244,12
  subsumption eq1248 eq100

theorem Equation42323216_implies_Equation69581861 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation69581861 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation70970200_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation70970200 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X4 ◇ ((((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) ◇ X5) ◇ ((X1 ◇ X1) ◇ X5))))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ (X2 ◇ X2)) ◇ (X3 ◇ (X0 ◇ (X1 ◇ ((X2 ◇ X4) ◇ (X0 ◇ ((X4 ◇ X5) ◇ (X2 ◇ X5))))))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ ((X2 ◇ ((X1 ◇ X4) ◇ (X0 ◇ ((X4 ◇ X5) ◇ (X1 ◇ X5))))) ◇ X0)))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 : G) : ((X0 ◇ X1) ◇ X0) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ ((X0 ◇ X1) ◇ X1))) := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ X1)) = ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))))) := superpose eq6 eq11 -- superposition 11,6
  have eq14 (X0 X1 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (((X0 ◇ X1) ◇ X0) ◇ ((X0 ◇ X1) ◇ X0))) := superpose eq11 eq6 -- superposition 6,11
  have eq16 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ ((X2 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X3 ◇ (((X0 ◇ X1) ◇ X0) ◇ (X2 ◇ ((X0 ◇ X1) ◇ ((X0 ◇ X1) ◇ X1))))))) = X3 := superpose eq11 eq6 -- superposition 6,11
  have eq30 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ (X0 ◇ X0)))) = X2 := superpose eq6 eq9 -- superposition 9,6
  have eq32 (X0 X1 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X0)) = ((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X0 ◇ X0)) := superpose eq9 eq9 -- superposition 9,9
  have eq38 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0))) := superpose eq30 eq30 -- superposition 30,30
  have eq41 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) := superpose eq30 eq30 -- superposition 30,30
  have eq60 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) := superpose eq41 eq38 -- forward demodulation 38,41
  have eq62 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq41 eq60 -- forward demodulation 60,41
  have eq84 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ (X3 ◇ ((((X1 ◇ X4) ◇ (X2 ◇ ((X4 ◇ X5) ◇ (X1 ◇ X5)))) ◇ ((X1 ◇ X6) ◇ (X0 ◇ ((X6 ◇ X7) ◇ (X1 ◇ X7))))) ◇ X0)))) = X3 := superpose eq6 eq8 -- superposition 8,6
  have eq175 (X0 X1 X2 : G) : (X2 ◇ X2) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq62 eq30 -- superposition 30,62
  have eq197 (X0 X2 : G) : (X0 ◇ X0) = (X2 ◇ X2) := superpose eq30 eq175 -- forward demodulation 175,30
  have eq385 (X0 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X2 ◇ (X3 ◇ X3)))) = X2 := superpose eq197 eq30 -- superposition 30,197
  have eq388 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq197 eq7 -- superposition 7,197
  have eq391 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ X2)) ◇ (X3 ◇ (X4 ◇ (X1 ◇ ((X2 ◇ X5) ◇ (X4 ◇ ((X5 ◇ X6) ◇ (X2 ◇ X6))))))))) = X3 := superpose eq197 eq9 -- superposition 9,197
  have eq502 (X0 X1 X2 X3 : G) : ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) = (((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1))) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X0 ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))))))) := superpose eq12 eq11 -- superposition 11,12
  have eq503 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) := superpose eq391 eq502 -- forward demodulation 502,391
  have eq542 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X1 ◇ X2)) = (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X0)) := superpose eq197 eq14 -- superposition 14,197
  have eq626 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ X1)) = (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X0 ◇ (X1 ◇ X1)))) := superpose eq503 eq30 -- superposition 30,503
  have eq663 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq385 eq626 -- forward demodulation 626,385
  have eq700 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X4 ◇ ((X3 ◇ ((X0 ◇ X0) ◇ ((((X0 ◇ X1) ◇ X2) ◇ ((X0 ◇ X1) ◇ X2)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))))) ◇ ((((X0 ◇ X1) ◇ X2) ◇ ((X0 ◇ X1) ◇ X2)) ◇ (((X0 ◇ X1) ◇ X2) ◇ ((X0 ◇ X1) ◇ X2))))))) = X4 := superpose eq32 eq10 -- superposition 10,32
  have eq745 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X4 ◇ (X3 ◇ ((X0 ◇ X0) ◇ ((((X0 ◇ X1) ◇ X2) ◇ ((X0 ◇ X1) ◇ X2)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))))))) = X4 := superpose eq663 eq700 -- forward demodulation 700,663
  have eq786 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X4 ◇ (X3 ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ X2) ◇ ((X0 ◇ X1) ◇ X2))))))) = X4 := superpose eq542 eq745 -- forward demodulation 745,542
  have eq821 (X0 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X4 ◇ (X3 ◇ (X0 ◇ X0))))) = X4 := superpose eq663 eq786 -- forward demodulation 786,663
  have eq834 (X0 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X4 ◇ X3))) = X4 := superpose eq663 eq821 -- forward demodulation 821,663
  have eq843 (X0 X3 X4 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X4 ◇ X3))) = X4 := superpose eq663 eq834 -- forward demodulation 834,663
  have eq861 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ ((X0 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (X0 ◇ X4))))) ◇ X3) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq663 eq10 -- superposition 10,663
  have eq893 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0)) = X0 := superpose eq663 eq6 -- superposition 6,663
  have eq898 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) = ((((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) := superpose eq663 eq8 -- superposition 8,663
  have eq949 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ X0) = ((((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) := superpose eq663 eq898 -- forward demodulation 898,663
  have eq970 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ ((X0 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (X0 ◇ X4))))) ◇ X3) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq663 eq861 -- forward demodulation 861,663
  have eq987 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ ((X0 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (X0 ◇ X4))))) ◇ X3) = X1 := superpose eq893 eq970 -- forward demodulation 970,893
  have eq1459 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) = ((X1 ◇ X1) ◇ X0) := superpose eq6 eq893 -- superposition 893,6
  have eq1463 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ ((X2 ◇ ((X1 ◇ X3) ◇ (X4 ◇ ((X3 ◇ X5) ◇ (X1 ◇ X5))))) ◇ X4))) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) := superpose eq10 eq893 -- superposition 893,10
  have eq1466 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ (X0 ◇ ((((X1 ◇ X3) ◇ (X2 ◇ ((X3 ◇ X4) ◇ (X1 ◇ X4)))) ◇ X5) ◇ ((X1 ◇ X1) ◇ X5)))) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) := superpose eq8 eq893 -- superposition 893,8
  have eq1598 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ (X0 ◇ ((((X1 ◇ X3) ◇ (X2 ◇ ((X3 ◇ X4) ◇ (X1 ◇ X4)))) ◇ X5) ◇ ((X1 ◇ X1) ◇ X5)))) := superpose eq663 eq1466 -- forward demodulation 1466,663
  have eq1600 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ ((X2 ◇ ((X1 ◇ X3) ◇ (X4 ◇ ((X3 ◇ X5) ◇ (X1 ◇ X5))))) ◇ X4))) := superpose eq663 eq1463 -- forward demodulation 1463,663
  have eq1628 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq949 eq1598 -- forward demodulation 1598,949
  have eq1630 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2)) := superpose eq987 eq1600 -- forward demodulation 1600,987
  have eq1641 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3))) ◇ (X4 ◇ (((X2 ◇ X3) ◇ X2) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X2 ◇ X3) ◇ X3))))))) = X4 := superpose eq62 eq16 -- superposition 16,62
  have eq1808 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3))) ◇ (X4 ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (X1 ◇ X1))))) = X4 := superpose eq1459 eq1641 -- forward demodulation 1641,1459
  have eq1877 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3))) ◇ (X4 ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3))))) = X4 := superpose eq542 eq1808 -- forward demodulation 1808,542
  have eq1927 (X0 X1 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X4)) = X4 := superpose eq1630 eq1877 -- forward demodulation 1877,1630
  have eq1962 (X0 X1 X4 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X4)) = X4 := superpose eq663 eq1927 -- forward demodulation 1927,663
  have eq2095 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ X2) ◇ X0) := superpose eq1962 eq893 -- superposition 893,1962
  have eq2869 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq2095 eq388 -- superposition 388,2095
  have eq8381 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X2 ◇ X5) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3)))) ◇ ((X0 ◇ X4) ◇ (((X5 ◇ X6) ◇ (X2 ◇ X6)) ◇ ((X4 ◇ X7) ◇ (X0 ◇ X7)))))) := superpose eq6 eq84 -- superposition 84,6
  have eq8469 (X0 X1 X2 X3 X5 X6 : G) : (X2 ◇ X5) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3)))) ◇ ((X0 ◇ X0) ◇ ((X5 ◇ X6) ◇ (X2 ◇ X6))))) := superpose eq1459 eq8381 -- forward demodulation 8381,1459
  have eq8527 (X0 X2 X5 X6 : G) : (X2 ◇ X5) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ ((X5 ◇ X6) ◇ (X2 ◇ X6))))) := superpose eq1459 eq8469 -- forward demodulation 8469,1459
  have eq8574 (X0 X2 X5 X6 : G) : (X2 ◇ X5) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((X5 ◇ X6) ◇ (X2 ◇ X6))))) := superpose eq663 eq8527 -- forward demodulation 8527,663
  have eq8597 (X0 X2 X5 X6 : G) : (X2 ◇ X5) = ((X0 ◇ X0) ◇ ((X5 ◇ X6) ◇ (X2 ◇ X6))) := superpose eq1962 eq8574 -- forward demodulation 8574,1962
  have eq8714 (X0 X1 : G) : (X1 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X1)) := superpose eq8597 eq843 -- superposition 843,8597
  have eq9296 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = (X0 ◇ X2) := superpose eq8714 eq8597 -- superposition 8597,8714
  have eq11412 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq9296 eq2869 -- superposition 2869,9296
  have eq11562 (X0 X1 : G) : sK0 ≠ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq1628 eq11412 -- forward demodulation 11412,1628
  subsumption eq11562 eq1962

theorem Equation42323216_implies_Equation70970200 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation70970200 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation70973958_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation70973958 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ (X0 ◇ ((X1 ◇ X3) ◇ (X2 ◇ X3))))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))) ◇ (X0 ◇ (X4 ◇ ((((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) ◇ X5) ◇ ((X2 ◇ X2) ◇ X5))))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ (X1 ◇ X1)) ◇ (X3 ◇ (X0 ◇ (X2 ◇ ((X4 ◇ X1) ◇ (X0 ◇ ((X1 ◇ X5) ◇ (X4 ◇ X5))))))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X3 ◇ ((X1 ◇ ((X4 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X5) ◇ (X4 ◇ X5))))) ◇ X0)))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq19 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ (X0 ◇ X0)))) = X2 := superpose eq6 eq10 -- superposition 10,6
  have eq20 (X0 X1 X2 X3 X4 : G) : (X3 ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ ((((X0 ◇ X0) ◇ X2) ◇ (X3 ◇ X2)) ◇ ((X0 ◇ X4) ◇ (X1 ◇ X4)))))) := superpose eq6 eq10 -- superposition 10,6
  have eq22 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X3 ◇ ((X1 ◇ (((X4 ◇ X4) ◇ X2) ◇ (X0 ◇ ((X2 ◇ ((X5 ◇ X4) ◇ (X6 ◇ ((X4 ◇ X7) ◇ (X5 ◇ X7))))) ◇ X6)))) ◇ X0)))) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq26 (X0 X2 X3 : G) : (X3 ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X3 ◇ X2))) := superpose eq6 eq20 -- forward demodulation 20,6
  have eq38 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((((X1 ◇ X2) ◇ (X0 ◇ X2)) ◇ (X1 ◇ X1)) ◇ (X3 ◇ (X0 ◇ X1)))) = X3 := superpose eq6 eq9 -- superposition 9,6
  have eq42 (X0 X1 X2 X3 X4 X5 X6 : G) : (X3 ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ ((X2 ◇ (X3 ◇ ((X4 ◇ X0) ◇ (X2 ◇ ((X0 ◇ X5) ◇ (X4 ◇ X5)))))) ◇ ((X0 ◇ X6) ◇ (X1 ◇ X6)))))) := superpose eq9 eq10 -- superposition 10,9
  have eq52 (X0 X2 X3 X4 X5 : G) : (X3 ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X3 ◇ ((X4 ◇ X0) ◇ (X2 ◇ ((X0 ◇ X5) ◇ (X4 ◇ X5))))))) := superpose eq6 eq42 -- forward demodulation 42,6
  have eq54 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0))) := superpose eq19 eq19 -- superposition 19,19
  have eq58 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) := superpose eq19 eq19 -- superposition 19,19
  have eq85 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) := superpose eq58 eq54 -- forward demodulation 54,58
  have eq86 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq58 eq85 -- forward demodulation 85,58
  have eq189 (X0 X1 X2 : G) : (X2 ◇ X2) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq86 eq19 -- superposition 19,86
  have eq213 (X0 X2 : G) : (X0 ◇ X0) = (X2 ◇ X2) := superpose eq19 eq189 -- forward demodulation 189,19
  have eq248 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq26 eq19 -- superposition 19,26
  have eq372 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3)))) ◇ ((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3))))) ◇ (X2 ◇ (X4 ◇ (((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3)))) ◇ (X1 ◇ X1))))) = X4 := superpose eq248 eq8 -- superposition 8,248
  have eq383 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((X1 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq248 eq6 -- superposition 6,248
  have eq389 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1))) = (X2 ◇ (X0 ◇ ((X3 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X4) ◇ (X3 ◇ X4)))))) := superpose eq248 eq9 -- superposition 9,248
  have eq397 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0)) = X0 := superpose eq248 eq6 -- superposition 6,248
  have eq450 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) = (X2 ◇ (X0 ◇ ((X3 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X4) ◇ (X3 ◇ X4)))))) := superpose eq248 eq389 -- forward demodulation 389,248
  have eq458 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3)))) ◇ ((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3))))) ◇ (X2 ◇ (X4 ◇ ((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3))))))) = X4 := superpose eq248 eq372 -- forward demodulation 372,248
  have eq473 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ (X0 ◇ ((X3 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X4) ◇ (X3 ◇ X4)))))) := superpose eq248 eq450 -- forward demodulation 450,248
  have eq478 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X2 ◇ (X4 ◇ ((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3))))))) = X4 := superpose eq383 eq458 -- forward demodulation 458,383
  have eq492 (X0 X1 X4 : G) : ((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ ((X1 ◇ X1) ◇ X4)) = X4 := superpose eq473 eq478 -- forward demodulation 478,473
  have eq495 (X0 X1 X4 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X4)) = X4 := superpose eq248 eq492 -- forward demodulation 492,248
  have eq557 (X0 X1 : G) : (((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq38 eq6 -- superposition 6,38
  have eq607 (X0 X1 : G) : (((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ X0)) = X0 := superpose eq495 eq557 -- forward demodulation 557,495
  have eq684 (X0 X1 : G) : ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X0 := superpose eq248 eq607 -- forward demodulation 607,248
  have eq940 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq213 eq7 -- superposition 7,213
  have eq1134 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (X2 ◇ X2)) = ((X0 ◇ X0) ◇ (X3 ◇ (X1 ◇ ((X4 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X5) ◇ (X4 ◇ X5))))))) := superpose eq213 eq52 -- superposition 52,213
  have eq1327 (X0 X1 X2 : G) : (X1 ◇ (X2 ◇ X2)) = ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X1)) := superpose eq473 eq1134 -- forward demodulation 1134,473
  have eq1423 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X1)) = X1 := superpose eq248 eq1327 -- forward demodulation 1327,248
  have eq2279 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X2)) = (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X0)) := superpose eq684 eq26 -- superposition 26,684
  have eq2292 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X2)) = (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X0)) := superpose eq1423 eq2279 -- forward demodulation 2279,1423
  have eq2354 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X2)) = ((X2 ◇ X2) ◇ (X1 ◇ X0)) := superpose eq248 eq2292 -- forward demodulation 2292,248
  have eq2392 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X2 ◇ X2) ◇ (X1 ◇ X0)) := superpose eq248 eq2354 -- forward demodulation 2354,248
  have eq3759 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) = ((X2 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X3 ◇ (X2 ◇ ((X4 ◇ X1) ◇ (X3 ◇ ((X1 ◇ X5) ◇ (X4 ◇ X5)))))))) := superpose eq9 eq397 -- superposition 397,9
  have eq3924 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) = ((X2 ◇ (X1 ◇ X1)) ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq473 eq3759 -- forward demodulation 3759,473
  have eq3975 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) = (X2 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq248 eq3924 -- forward demodulation 3924,248
  have eq4012 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq2392 eq3975 -- forward demodulation 3975,2392
  have eq4245 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X1)) = (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X2) ◇ (((X1 ◇ X4) ◇ (X0 ◇ X4)) ◇ ((X2 ◇ ((X5 ◇ X3) ◇ (X6 ◇ ((X3 ◇ X7) ◇ (X5 ◇ X7))))) ◇ X6)))) ◇ (X1 ◇ X1)) := superpose eq22 eq52 -- superposition 52,22
  have eq4305 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X1)) = ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X2) ◇ (((X1 ◇ X4) ◇ (X0 ◇ X4)) ◇ ((X2 ◇ ((X5 ◇ X3) ◇ (X6 ◇ ((X3 ◇ X7) ◇ (X5 ◇ X7))))) ◇ X6)))) := superpose eq248 eq4245 -- forward demodulation 4245,248
  have eq4530 (X0 X1 X4 : G) : ((X1 ◇ X4) ◇ (X0 ◇ X4)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X1)) := superpose eq10 eq4305 -- forward demodulation 4305,10
  have eq4751 (X0 X1 X4 : G) : (X1 ◇ X0) = ((X1 ◇ X4) ◇ (X0 ◇ X4)) := superpose eq2392 eq4530 -- forward demodulation 4530,2392
  have eq5570 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq4751 eq940 -- superposition 940,4751
  have eq5762 (X0 : G) : sK0 ≠ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq4012 eq5570 -- forward demodulation 5570,4012
  subsumption eq5762 eq1423

theorem Equation42323216_implies_Equation70973958 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation70973958 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation70978107 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation70978107 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation70978190_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation70978190 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4))))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (X0 ◇ (X6 ◇ ((((X3 ◇ X4) ◇ (X0 ◇ ((X4 ◇ X5) ◇ (X3 ◇ X5)))) ◇ X7) ◇ ((X2 ◇ X2) ◇ X7))))) = X6 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (X3 ◇ X3)) ◇ (X4 ◇ (X0 ◇ (X2 ◇ ((X5 ◇ X6) ◇ (X0 ◇ ((X6 ◇ X7) ◇ (X5 ◇ X7))))))))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4)))) ◇ (X5 ◇ X0))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 : G) : (X2 ◇ X0) = ((X3 ◇ X3) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) := superpose eq6 eq6 -- superposition 6,6
  have eq15 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ (X3 ◇ X3)) = ((X4 ◇ X4) ◇ ((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X5) ◇ (X0 ◇ X5))))) := superpose eq12 eq12 -- superposition 12,12
  have eq19 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((X3 ◇ X3) ◇ (X0 ◇ X1)) := superpose eq12 eq12 -- superposition 12,12
  have eq20 (X0 X1 X2 X3 : G) : (X2 ◇ (X0 ◇ X1)) = ((X3 ◇ X3) ◇ ((X0 ◇ X1) ◇ X2)) := superpose eq12 eq6 -- superposition 6,12
  have eq22 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = ((X2 ◇ X2) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq12 eq6 -- superposition 6,12
  have eq27 (X0 X3 : G) : (X0 ◇ X0) = (X3 ◇ X3) := superpose eq12 eq22 -- forward demodulation 22,12
  have eq30 (X2 X3 : G) : (X2 ◇ (X3 ◇ X3)) = X2 := superpose eq6 eq15 -- forward demodulation 15,6
  have eq112 (X0 X1 X2 X3 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ X0))) ◇ (X5 ◇ X3))) = X5 := superpose eq27 eq11 -- superposition 11,27
  have eq116 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq27 eq7 -- superposition 7,27
  have eq128 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = ((X3 ◇ X3) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq27 eq12 -- superposition 12,27
  have eq129 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ (X0 ◇ X0)) ◇ (X5 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4))))) = X5 := superpose eq27 eq11 -- superposition 11,27
  have eq132 (X0 X2 X3 X4 X5 : G) : ((X5 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4))) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X0))) = X5 := superpose eq20 eq129 -- forward demodulation 129,20
  have eq133 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X1)) := superpose eq20 eq128 -- forward demodulation 128,20
  have eq144 (X0 X2 X3 X5 : G) : ((X5 ◇ X3) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ X0)))) = X5 := superpose eq20 eq112 -- forward demodulation 112,20
  have eq159 (X2 X3 X4 X5 : G) : ((X5 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4))) ◇ (X2 ◇ X3)) = X5 := superpose eq30 eq132 -- forward demodulation 132,30
  have eq167 (X0 X3 X5 : G) : ((X5 ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)) = X5 := superpose eq133 eq144 -- forward demodulation 144,133
  have eq193 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ (((((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ ((X6 ◇ ((X1 ◇ X7) ◇ (X0 ◇ X7))) ◇ (X0 ◇ X1)))) ◇ X8) ◇ ((X9 ◇ X9) ◇ X8))))) = X4 := superpose eq12 eq8 -- superposition 8,12
  have eq292 (X0 X1 X3 X4 X5 X6 X7 X8 X9 : G) : ((X4 ◇ (((((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ ((X6 ◇ ((X1 ◇ X7) ◇ (X0 ◇ X7))) ◇ (X0 ◇ X1)))) ◇ X8) ◇ ((X9 ◇ X9) ◇ X8))) ◇ X3) = X4 := superpose eq133 eq193 -- forward demodulation 193,133
  have eq347 (X0 X1 X3 X4 X5 X6 X7 : G) : ((X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ ((X6 ◇ ((X1 ◇ X7) ◇ (X0 ◇ X7))) ◇ (X0 ◇ X1))))) ◇ X3) = X4 := superpose eq167 eq292 -- forward demodulation 292,167
  have eq382 (X3 X4 X5 X6 : G) : ((X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ (X3 ◇ X6))) ◇ X3) = X4 := superpose eq159 eq347 -- forward demodulation 347,159
  have eq1231 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = (X0 ◇ X2) := superpose eq133 eq12 -- superposition 12,133
  have eq1486 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ ((X1 ◇ X1) ◇ sK0)))) := superpose eq19 eq116 -- superposition 116,19
  have eq1511 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X2 ◇ (X4 ◇ ((X6 ◇ X7) ◇ (X1 ◇ ((X7 ◇ X8) ◇ (X6 ◇ X8)))))) = ((X3 ◇ X3) ◇ ((X4 ◇ (X5 ◇ X5)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2)))) := superpose eq19 eq9 -- superposition 9,19
  have eq1546 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X3) ◇ X4) = ((X5 ◇ X5) ◇ ((X4 ◇ (X1 ◇ X3)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2)))) := superpose eq19 eq12 -- superposition 12,19
  have eq1668 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X1 ◇ X3))) = ((X2 ◇ X3) ◇ X4) := superpose eq20 eq1546 -- forward demodulation 1546,20
  have eq1702 (X0 X1 X2 X4 X5 X6 X7 X8 : G) : (X2 ◇ (X4 ◇ ((X6 ◇ X7) ◇ (X1 ◇ ((X7 ◇ X8) ◇ (X6 ◇ X8)))))) = (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X5 ◇ X5))) := superpose eq20 eq1511 -- forward demodulation 1511,20
  have eq1718 (X1 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq20 eq1486 -- forward demodulation 1486,20
  have eq1807 (X1 X2 X3 X4 : G) : ((X2 ◇ X3) ◇ X4) = ((X2 ◇ X1) ◇ (X4 ◇ (X1 ◇ X3))) := superpose eq133 eq1668 -- forward demodulation 1668,133
  have eq1837 (X0 X1 X2 X4 X6 X7 X8 : G) : (X2 ◇ (X4 ◇ ((X6 ◇ X7) ◇ (X1 ◇ ((X7 ◇ X8) ◇ (X6 ◇ X8)))))) = (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X4) := superpose eq30 eq1702 -- forward demodulation 1702,30
  have eq1927 (X1 X2 X4 X6 X7 X8 : G) : (X2 ◇ (X4 ◇ ((X6 ◇ X7) ◇ (X1 ◇ ((X7 ◇ X8) ◇ (X6 ◇ X8)))))) = ((X2 ◇ X1) ◇ X4) := superpose eq133 eq1837 -- forward demodulation 1837,133
  have eq1977 (X1 X2 X4 X6 X7 : G) : ((X2 ◇ X1) ◇ X4) = (X2 ◇ (X4 ◇ ((X6 ◇ X7) ◇ (X1 ◇ (X7 ◇ X6))))) := superpose eq1231 eq1927 -- forward demodulation 1927,1231
  have eq2000 (X1 X2 X4 X6 : G) : ((X2 ◇ X1) ◇ X4) = (X2 ◇ (X4 ◇ ((X6 ◇ X6) ◇ X1))) := superpose eq1807 eq1977 -- forward demodulation 1977,1807
  have eq3525 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1))) ◇ sK1))) := superpose eq382 eq1718 -- superposition 1718,382
  have eq3610 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1))) := superpose eq2000 eq3525 -- forward demodulation 3525,2000
  have eq3706 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq12 eq3610 -- forward demodulation 3610,12
  subsumption eq3706 eq30

theorem Equation42323216_implies_Equation70978190 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation70978190 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation71557731 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation71557731 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation71558182_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation71558182 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X0 ◇ (X4 ◇ X2)) ◇ (X3 ◇ X4)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X6 ◇ (X7 ◇ (X2 ◇ X2))) ◇ (((X3 ◇ X4) ◇ ((X0 ◇ (X5 ◇ X3)) ◇ (X4 ◇ X5))) ◇ X7)))) = X6 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 : G) : (X6 ◇ X6) = ((X1 ◇ X1) ◇ ((((X0 ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2)) ◇ X5) ◇ (X0 ◇ (X5 ◇ (X3 ◇ X4))))) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (X3 ◇ X3)) ◇ ((X4 ◇ (((X5 ◇ X6) ◇ ((X0 ◇ (X7 ◇ X5)) ◇ (X6 ◇ X7))) ◇ X2)) ◇ X0))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ (X5 ◇ X3)) ◇ (X4 ◇ X5)) ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ (X3 ◇ X4)) ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq25 (X0 X1 X2 X3 X4 X6 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4)) = ((X6 ◇ X6) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4)) := superpose eq12 eq12 -- superposition 12,12
  have eq37 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4) = (((X0 ◇ (X5 ◇ X2)) ◇ (X3 ◇ X5)) ◇ X4) := superpose eq12 eq12 -- superposition 12,12
  have eq46 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ X6) = ((X5 ◇ X5) ◇ ((X6 ◇ (X4 ◇ (X2 ◇ X3))) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4))) := superpose eq12 eq6 -- superposition 6,12
  have eq47 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ ((((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X0 ◇ X2)) ◇ X3)) = X3 := superpose eq12 eq6 -- superposition 6,12
  have eq92 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X6 ◇ X6) = ((X7 ◇ X7) ◇ (((((X8 ◇ X8) ◇ (X9 ◇ X0)) ◇ (X1 ◇ X9)) ◇ (X5 ◇ (X3 ◇ X4))) ◇ ((((X0 ◇ X1) ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2)) ◇ X5))) := superpose eq12 eq10 -- superposition 10,12
  have eq97 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((X3 ◇ X3) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq6 eq10 -- superposition 10,6
  have eq99 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq10 eq10 -- superposition 10,10
  have eq129 (X0 X1 X6 X8 X9 : G) : (X6 ◇ X6) = ((X0 ◇ X1) ◇ (((X8 ◇ X8) ◇ (X9 ◇ X0)) ◇ (X1 ◇ X9))) := superpose eq46 eq92 -- forward demodulation 92,46
  have eq168 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq99 eq7 -- superposition 7,99
  have eq259 (X0 X1 X2 X3 X4 X5 X6 : G) : (X5 ◇ X5) = ((X6 ◇ X6) ◇ (X0 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X0 ◇ (X4 ◇ X2)) ◇ (X3 ◇ X4)))))) := superpose eq8 eq10 -- superposition 10,8
  have eq282 (X0 X5 X6 : G) : (X5 ◇ X5) = ((X6 ◇ X6) ◇ (X0 ◇ X0)) := superpose eq6 eq259 -- forward demodulation 259,6
  have eq283 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3)) ◇ X0) ◇ sK0) ◇ sK2) ◇ ((((((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3)) ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq12 eq168 -- superposition 168,12
  have eq549 (X0 X1 X2 X3 X4 : G) : (X2 ◇ ((X4 ◇ X4) ◇ (X1 ◇ X0))) = ((X3 ◇ X3) ◇ ((X0 ◇ X1) ◇ X2)) := superpose eq11 eq8 -- superposition 8,11
  have eq722 (X0 X1 X2 X3 : G) : (X3 ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X0))) := superpose eq282 eq6 -- superposition 6,282
  have eq1172 (X0 X1 X4 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X4)) = X4 := superpose eq282 eq47 -- superposition 47,282
  have eq1756 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X6 ◇ X6) ◇ (((X2 ◇ X1) ◇ (X5 ◇ X5)) ◇ X4)) = (X4 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ X3)))) := superpose eq549 eq549 -- superposition 549,549
  have eq1761 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ X0)) = ((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X1)) := superpose eq99 eq549 -- superposition 549,99
  have eq1824 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4))) = (X1 ◇ ((X5 ◇ X5) ◇ ((X3 ◇ X6) ◇ (X4 ◇ (X6 ◇ X2))))) := superpose eq12 eq549 -- superposition 549,12
  have eq1860 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ (X2 ◇ X1)) = ((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X4) ◇ (X5 ◇ X4)) ◇ (X3 ◇ X5))))) := superpose eq549 eq47 -- superposition 47,549
  have eq1879 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X3) = ((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ X2)))) := superpose eq549 eq6 -- superposition 6,549
  have eq2169 (X1 X2 X3 : G) : (X1 ◇ X3) = ((X1 ◇ X2) ◇ (X3 ◇ X2)) := superpose eq1172 eq1879 -- forward demodulation 1879,1172
  have eq2171 (X1 X2 X3 X4 X5 X7 : G) : ((X1 ◇ X2) ◇ (((X3 ◇ X4) ◇ (X5 ◇ X4)) ◇ (X3 ◇ X5))) = ((X7 ◇ X7) ◇ (X2 ◇ X1)) := superpose eq1172 eq1860 -- forward demodulation 1860,1172
  have eq2186 (X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ X4) = (X1 ◇ ((X5 ◇ X5) ◇ ((X3 ◇ X6) ◇ (X4 ◇ (X6 ◇ X2))))) := superpose eq1172 eq1824 -- forward demodulation 1824,1172
  have eq2222 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq1172 eq1761 -- forward demodulation 1761,1172
  have eq2227 (X1 X2 X4 X5 X6 : G) : ((X6 ◇ X6) ◇ (((X2 ◇ X1) ◇ (X5 ◇ X5)) ◇ X4)) = (X4 ◇ (X2 ◇ X1)) := superpose eq722 eq1756 -- forward demodulation 1756,722
  have eq2245 (X1 X2 X3 X5 X7 : G) : ((X7 ◇ X7) ◇ (X2 ◇ X1)) = ((X1 ◇ X2) ◇ ((X3 ◇ X5) ◇ (X3 ◇ X5))) := superpose eq2169 eq2171 -- forward demodulation 2171,2169
  have eq2260 (X1 X2 X4 X6 : G) : (X4 ◇ (X2 ◇ X1)) = ((X6 ◇ X6) ◇ ((X2 ◇ X1) ◇ X4)) := superpose eq2222 eq2227 -- forward demodulation 2227,2222
  have eq2267 (X1 X2 X7 : G) : (X1 ◇ X2) = ((X7 ◇ X7) ◇ (X2 ◇ X1)) := superpose eq2222 eq2245 -- forward demodulation 2245,2222
  have eq2746 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4))) ◇ X5)) = (((X5 ◇ (X6 ◇ (X7 ◇ X7))) ◇ (((X1 ◇ (X2 ◇ X3)) ◇ X4) ◇ X6)) ◇ X8) := superpose eq25 eq12 -- superposition 12,25
  have eq2747 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ (((X1 ◇ (X2 ◇ X3)) ◇ X4) ◇ X7)) ◇ X5)) = (((X5 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4))) ◇ (X7 ◇ (X6 ◇ X6))) ◇ X8) := superpose eq25 eq12 -- superposition 12,25
  have eq2784 (X0 X1 X2 X3 X4 X5 X7 X8 X9 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ (((X1 ◇ (X2 ◇ X3)) ◇ X4) ◇ X7)) ◇ X5)) = (((X5 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4))) ◇ X7) ◇ X8) := superpose eq2222 eq2747 -- forward demodulation 2747,2222
  have eq2785 (X0 X1 X2 X3 X4 X5 X6 X8 X9 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4))) ◇ X5)) = (((X5 ◇ X6) ◇ (((X1 ◇ (X2 ◇ X3)) ◇ X4) ◇ X6)) ◇ X8) := superpose eq2222 eq2746 -- forward demodulation 2746,2222
  have eq2917 (X1 X2 X3 X4 X5 X7 X8 X9 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ (((X1 ◇ (X2 ◇ X3)) ◇ X4) ◇ X7)) ◇ X5)) = (((X5 ◇ (X4 ◇ (X1 ◇ (X2 ◇ X3)))) ◇ X7) ◇ X8) := superpose eq2260 eq2784 -- forward demodulation 2784,2260
  have eq2918 (X0 X1 X2 X3 X4 X5 X8 X9 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4))) ◇ X5)) = ((X5 ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4)) ◇ X8) := superpose eq2169 eq2785 -- forward demodulation 2785,2169
  have eq3009 (X1 X2 X3 X4 X5 X7 X8 : G) : (((X5 ◇ (X4 ◇ (X1 ◇ (X2 ◇ X3)))) ◇ X7) ◇ X8) = (X5 ◇ (X8 ◇ (((X1 ◇ (X2 ◇ X3)) ◇ X4) ◇ X7))) := superpose eq2260 eq2917 -- forward demodulation 2917,2260
  have eq3010 (X0 X1 X2 X3 X4 X5 X8 : G) : ((X5 ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4)) ◇ X8) = (X5 ◇ (X8 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4)))) := superpose eq2260 eq2918 -- forward demodulation 2918,2260
  have eq3087 (X1 X2 X3 X4 X5 X8 : G) : ((X5 ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4)) ◇ X8) = (X5 ◇ (X8 ◇ (X4 ◇ (X1 ◇ (X2 ◇ X3))))) := superpose eq2260 eq3010 -- forward demodulation 3010,2260
  have eq3374 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X4 ◇ (X5 ◇ ((X3 ◇ X2) ◇ X0))) ◇ (X6 ◇ X5)) ◇ X7) = (((X4 ◇ (X0 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3)))) ◇ (X6 ◇ (X8 ◇ X8))) ◇ X7) := superpose eq549 eq37 -- superposition 37,549
  have eq3389 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X3 ◇ (X4 ◇ X5)) ◇ (X6 ◇ X4)) ◇ X7) = (((X3 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2)))) ◇ (X6 ◇ X5)) ◇ X7) := superpose eq97 eq37 -- superposition 37,97
  have eq3395 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)))) ◇ (X6 ◇ X2)) ◇ X7) = ((X0 ◇ (X6 ◇ (X4 ◇ X5))) ◇ X7) := superpose eq6 eq37 -- superposition 37,6
  have eq3399 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X5 ◇ X5) ◇ (X6 ◇ X4)) ◇ (X7 ◇ X6)) ◇ X8) = ((((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4)) ◇ (X7 ◇ (X1 ◇ (X2 ◇ X3)))) ◇ X8) := superpose eq25 eq37 -- superposition 37,25
  have eq3407 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4))) ◇ (X5 ◇ X3)) ◇ X6) = (((X0 ◇ X0) ◇ (X5 ◇ ((X7 ◇ X7) ◇ (X4 ◇ X1)))) ◇ X6) := superpose eq129 eq37 -- superposition 37,129
  have eq3411 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X3 ◇ (X4 ◇ (X2 ◇ X1))) ◇ (X5 ◇ X4)) ◇ X6) = ((((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X5 ◇ (X7 ◇ X7))) ◇ X6) := superpose eq549 eq37 -- superposition 37,549
  have eq3438 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2)) ◇ X5) = (((X1 ◇ (X4 ◇ X3)) ◇ (X0 ◇ X0)) ◇ X5) := superpose eq99 eq37 -- superposition 37,99
  have eq3627 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) = (X4 ◇ ((X5 ◇ X5) ◇ ((X3 ◇ X6) ◇ (X0 ◇ (X6 ◇ X2))))) := superpose eq37 eq549 -- superposition 549,37
  have eq3702 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (((X5 ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X7 ◇ ((X0 ◇ (X6 ◇ X2)) ◇ (X3 ◇ X6)))) ◇ X8) = ((X9 ◇ X9) ◇ ((X8 ◇ (X4 ◇ X7)) ◇ X5)) := superpose eq37 eq12 -- superposition 12,37
  have eq3714 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ sK2) ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq37 eq283 -- superposition 283,37
  have eq3768 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK1))) := superpose eq2169 eq3714 -- forward demodulation 3714,2169
  have eq3778 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X5 ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X7 ◇ ((X0 ◇ (X6 ◇ X2)) ◇ (X3 ◇ X6)))) ◇ X8) = (X5 ◇ (X8 ◇ (X4 ◇ X7))) := superpose eq2260 eq3702 -- forward demodulation 3702,2260
  have eq3850 (X0 X1 X2 X3 X4 X7 : G) : ((X4 ◇ (X2 ◇ X3)) ◇ X0) = ((X7 ◇ X7) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) := superpose eq2186 eq3627 -- forward demodulation 3627,2186
  have eq4008 (X1 X2 X3 X4 X5 : G) : (((X1 ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2)) ◇ X5) = ((X1 ◇ (X4 ◇ X3)) ◇ X5) := superpose eq2222 eq3438 -- forward demodulation 3438,2222
  have eq4035 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X3 ◇ (X4 ◇ (X2 ◇ X1))) ◇ (X5 ◇ X4)) ◇ X6) = ((((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ X5) ◇ X6) := superpose eq2222 eq3411 -- forward demodulation 3411,2222
  have eq4037 (X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4))) ◇ (X5 ◇ X3)) ◇ X6) = ((((X7 ◇ X7) ◇ (X4 ◇ X1)) ◇ X5) ◇ X6) := superpose eq2267 eq3407 -- forward demodulation 3407,2267
  have eq4045 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X5 ◇ X5) ◇ (X6 ◇ X4)) ◇ (X7 ◇ X6)) ◇ X8) = (((X0 ◇ X0) ◇ ((X7 ◇ (X1 ◇ (X2 ◇ X3))) ◇ (X4 ◇ (X1 ◇ (X2 ◇ X3))))) ◇ X8) := superpose eq3087 eq3399 -- forward demodulation 3399,3087
  have eq4049 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ (X6 ◇ (X4 ◇ X5))) ◇ X7) = ((X1 ◇ X1) ◇ (X7 ◇ ((((X0 ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)) ◇ X2) ◇ (X6 ◇ X2)))) := superpose eq3009 eq3395 -- forward demodulation 3395,3009
  have eq4055 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X3 ◇ (X4 ◇ X5)) ◇ (X6 ◇ X4)) ◇ X7) = (X3 ◇ (X7 ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X0)) ◇ (X6 ◇ X5)))) := superpose eq3009 eq3389 -- forward demodulation 3389,3009
  have eq4070 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X4 ◇ (X5 ◇ ((X3 ◇ X2) ◇ X0))) ◇ (X6 ◇ X5)) ◇ X7) = (X4 ◇ (X7 ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ X0) ◇ (X6 ◇ (X8 ◇ X8))))) := superpose eq3009 eq3374 -- forward demodulation 3374,3009
  have eq4180 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (sK1 ◇ ((((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)) ◇ X6) ◇ X5))))) := superpose eq3009 eq3768 -- forward demodulation 3768,3009
  have eq4190 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X5 ◇ (X8 ◇ (X4 ◇ X7))) = ((X5 ◇ ((X7 ◇ ((X0 ◇ (X6 ◇ X2)) ◇ (X3 ◇ X6))) ◇ (X4 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))))) ◇ X8) := superpose eq3087 eq3778 -- forward demodulation 3778,3087
  have eq4247 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ (X2 ◇ X3)) ◇ X0) = (X4 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) := superpose eq2260 eq3850 -- forward demodulation 3850,2260
  have eq4397 (X1 X2 X3 X4 X5 X6 : G) : (((X3 ◇ (X4 ◇ (X2 ◇ X1))) ◇ (X5 ◇ X4)) ◇ X6) = (((X3 ◇ (X1 ◇ X2)) ◇ X5) ◇ X6) := superpose eq2260 eq4035 -- forward demodulation 4035,2260
  have eq4399 (X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4))) ◇ (X5 ◇ X3)) ◇ X6) = (((X1 ◇ X4) ◇ X5) ◇ X6) := superpose eq2267 eq4037 -- forward demodulation 4037,2267
  have eq4407 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X5 ◇ X5) ◇ (X6 ◇ X4)) ◇ (X7 ◇ X6)) ◇ X8) = ((X0 ◇ X0) ◇ (X8 ◇ ((X4 ◇ (X1 ◇ (X2 ◇ X3))) ◇ (X7 ◇ (X1 ◇ (X2 ◇ X3)))))) := superpose eq3087 eq4045 -- forward demodulation 4045,3087
  have eq4411 (X0 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ (X6 ◇ (X4 ◇ X5))) ◇ X7) = (((((X0 ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)) ◇ X2) ◇ (X6 ◇ X2)) ◇ X7) := superpose eq2267 eq4049 -- forward demodulation 4049,2267
  have eq4415 (X0 X3 X4 X5 X6 X7 : G) : (((X3 ◇ (X4 ◇ X5)) ◇ (X6 ◇ X4)) ◇ X7) = (X3 ◇ (X7 ◇ ((X0 ◇ X0) ◇ (X6 ◇ X5)))) := superpose eq2267 eq4055 -- forward demodulation 4055,2267
  have eq4430 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X4 ◇ (X5 ◇ ((X3 ◇ X2) ◇ X0))) ◇ (X6 ◇ X5)) ◇ X7) = (X4 ◇ (X7 ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ X0) ◇ X6))) := superpose eq2222 eq4070 -- forward demodulation 4070,2222
  have eq4518 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ ((X5 ◇ (X4 ◇ X6)) ◇ ((sK1 ◇ ((((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)) ◇ X6) ◇ X5)) ◇ (X4 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))))))) := superpose eq3087 eq4180 -- forward demodulation 4180,3087
  have eq4527 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X5 ◇ (X8 ◇ (X4 ◇ X7))) = (X5 ◇ (X8 ◇ ((X4 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) ◇ (X7 ◇ ((X0 ◇ (X6 ◇ X2)) ◇ (X3 ◇ X6)))))) := superpose eq3087 eq4190 -- forward demodulation 4190,3087
  have eq4714 (X1 X2 X3 X5 X6 : G) : (((X3 ◇ (X1 ◇ X2)) ◇ X5) ◇ X6) = ((X3 ◇ (X5 ◇ (X2 ◇ X1))) ◇ X6) := superpose eq4008 eq4397 -- forward demodulation 4397,4008
  have eq4716 (X1 X2 X4 X5 X6 : G) : (((X1 ◇ X4) ◇ X5) ◇ X6) = (((X1 ◇ X2) ◇ (X5 ◇ (X2 ◇ X4))) ◇ X6) := superpose eq4008 eq4399 -- forward demodulation 4399,4008
  have eq4721 (X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X5 ◇ X5) ◇ (X6 ◇ X4)) ◇ (X7 ◇ X6)) ◇ X8) = (((X4 ◇ (X1 ◇ (X2 ◇ X3))) ◇ (X7 ◇ (X1 ◇ (X2 ◇ X3)))) ◇ X8) := superpose eq2267 eq4407 -- forward demodulation 4407,2267
  have eq4723 (X0 X3 X4 X5 X6 X7 : G) : ((X0 ◇ (X6 ◇ (X4 ◇ X5))) ◇ X7) = ((((X0 ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)) ◇ X6) ◇ X7) := superpose eq2169 eq4411 -- forward demodulation 4411,2169
  have eq4726 (X3 X4 X5 X6 X7 : G) : (((X3 ◇ (X4 ◇ X5)) ◇ (X6 ◇ X4)) ◇ X7) = (X3 ◇ (X7 ◇ (X5 ◇ X6))) := superpose eq2267 eq4415 -- forward demodulation 4415,2267
  have eq4741 (X0 X2 X3 X4 X5 X6 X7 : G) : (((X4 ◇ (X5 ◇ ((X3 ◇ X2) ◇ X0))) ◇ (X6 ◇ X5)) ◇ X7) = (X4 ◇ (X7 ◇ (((X3 ◇ X2) ◇ X0) ◇ X6))) := superpose eq2267 eq4430 -- forward demodulation 4430,2267
  have eq4818 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ ((X5 ◇ (X4 ◇ X6)) ◇ ((sK1 ◇ ((((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)) ◇ X6) ◇ X5)) ◇ ((X4 ◇ (X2 ◇ X3)) ◇ X0))))) := superpose eq4247 eq4518 -- forward demodulation 4518,4247
  have eq4826 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X5 ◇ (X8 ◇ (X4 ◇ X7))) = (X5 ◇ (X8 ◇ (X4 ◇ ((X7 ◇ ((X0 ◇ (X6 ◇ X2)) ◇ (X3 ◇ X6))) ◇ ((X3 ◇ X1) ◇ (X0 ◇ (X1 ◇ X2))))))) := superpose eq3087 eq4527 -- forward demodulation 4527,3087
  have eq4987 (X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X5 ◇ X5) ◇ (X6 ◇ X4)) ◇ (X7 ◇ X6)) ◇ X8) = ((X4 ◇ ((X7 ◇ (X1 ◇ (X2 ◇ X3))) ◇ ((X2 ◇ X3) ◇ X1))) ◇ X8) := superpose eq4714 eq4721 -- forward demodulation 4721,4714
  have eq4989 (X0 X3 X4 X5 X6 X7 : G) : ((X0 ◇ (X6 ◇ (X4 ◇ X5))) ◇ X7) = (((X0 ◇ (X3 ◇ X4)) ◇ (X6 ◇ (X3 ◇ X5))) ◇ X7) := superpose eq4714 eq4723 -- forward demodulation 4723,4714
  have eq4991 (X3 X4 X5 X6 X7 : G) : (X3 ◇ (X7 ◇ (X5 ◇ X6))) = ((X3 ◇ ((X6 ◇ X4) ◇ (X5 ◇ X4))) ◇ X7) := superpose eq4714 eq4726 -- forward demodulation 4726,4714
  have eq5002 (X0 X2 X3 X4 X6 X7 : G) : (X4 ◇ (X7 ◇ (((X3 ◇ X2) ◇ X0) ◇ X6))) = ((X4 ◇ (X6 ◇ ((X3 ◇ X2) ◇ X0))) ◇ X7) := superpose eq4008 eq4741 -- forward demodulation 4741,4008
  have eq5067 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ ((X5 ◇ (X4 ◇ X6)) ◇ ((sK1 ◇ (((X0 ◇ (X7 ◇ X2)) ◇ (X6 ◇ (X7 ◇ X3))) ◇ X5)) ◇ ((X4 ◇ (X2 ◇ X3)) ◇ X0))))) := superpose eq4714 eq4818 -- forward demodulation 4818,4714
  have eq5075 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X5 ◇ (X8 ◇ (X4 ◇ X7))) = (X5 ◇ (X8 ◇ (X4 ◇ (X7 ◇ (((X3 ◇ X1) ◇ (X0 ◇ (X1 ◇ X2))) ◇ ((X3 ◇ X6) ◇ (X0 ◇ (X6 ◇ X2)))))))) := superpose eq3087 eq4826 -- forward demodulation 4826,3087
  have eq5210 (X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X5 ◇ X5) ◇ (X6 ◇ X4)) ◇ (X7 ◇ X6)) ◇ X8) = (X4 ◇ (X8 ◇ (((X2 ◇ X3) ◇ X1) ◇ (X7 ◇ (X1 ◇ (X2 ◇ X3)))))) := superpose eq3087 eq4987 -- forward demodulation 4987,3087
  have eq5212 (X0 X3 X4 X5 X6 X7 : G) : ((X0 ◇ (X6 ◇ (X4 ◇ X5))) ◇ X7) = ((X0 ◇ ((X6 ◇ (X3 ◇ X5)) ◇ (X4 ◇ X3))) ◇ X7) := superpose eq4714 eq4989 -- forward demodulation 4989,4714
  have eq5214 (X3 X5 X6 X7 : G) : (X3 ◇ (X7 ◇ (X5 ◇ X6))) = ((X3 ◇ (X6 ◇ X5)) ◇ X7) := superpose eq2169 eq4991 -- forward demodulation 4991,2169
  have eq5273 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ ((X5 ◇ (X4 ◇ X6)) ◇ (sK1 ◇ (((X4 ◇ (X2 ◇ X3)) ◇ X0) ◇ (X5 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X6 ◇ (X7 ◇ X3))))))))) := superpose eq3087 eq5067 -- forward demodulation 5067,3087
  have eq5281 (X0 X2 X3 X4 X5 X6 X7 X8 : G) : (X5 ◇ (X8 ◇ (X4 ◇ X7))) = (X5 ◇ (X8 ◇ (X4 ◇ (X7 ◇ (((X3 ◇ X2) ◇ X0) ◇ ((X3 ◇ X6) ◇ (X0 ◇ (X6 ◇ X2)))))))) := superpose eq4716 eq5075 -- forward demodulation 5075,4716
  have eq5409 (X1 X2 X3 X4 X5 X7 X8 : G) : (X4 ◇ (X8 ◇ (((X2 ◇ X3) ◇ X1) ◇ (X7 ◇ (X1 ◇ (X2 ◇ X3)))))) = (((X5 ◇ X5) ◇ (X7 ◇ X4)) ◇ X8) := superpose eq4008 eq5210 -- forward demodulation 5210,4008
  have eq5411 (X0 X3 X4 X5 X6 X7 : G) : ((X0 ◇ (X6 ◇ (X4 ◇ X5))) ◇ X7) = (X0 ◇ (X7 ◇ ((X4 ◇ X3) ◇ (X6 ◇ (X3 ◇ X5))))) := superpose eq3087 eq5212 -- forward demodulation 5212,3087
  have eq5468 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (X5 ◇ ((sK1 ◇ (((X4 ◇ (X2 ◇ X3)) ◇ X0) ◇ (X5 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X6 ◇ (X7 ◇ X3)))))) ◇ (X6 ◇ X4))))) := superpose eq5214 eq5273 -- forward demodulation 5273,5214
  have eq5596 (X1 X2 X3 X4 X5 X7 X8 : G) : (X4 ◇ (X8 ◇ (((X2 ◇ X3) ◇ X1) ◇ (X7 ◇ (X1 ◇ (X2 ◇ X3)))))) = ((X5 ◇ X5) ◇ (X8 ◇ (X4 ◇ X7))) := superpose eq5214 eq5409 -- forward demodulation 5409,5214
  have eq5598 (X0 X3 X4 X5 X6 X7 : G) : (X0 ◇ (X7 ◇ ((X4 ◇ X3) ◇ (X6 ◇ (X3 ◇ X5))))) = (X0 ◇ (X7 ◇ ((X4 ◇ X5) ◇ X6))) := superpose eq5214 eq5411 -- forward demodulation 5411,5214
  have eq5651 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (X5 ◇ (sK1 ◇ ((X6 ◇ X4) ◇ ((X5 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X6 ◇ (X7 ◇ X3)))) ◇ ((X4 ◇ (X2 ◇ X3)) ◇ X0))))))) := superpose eq5214 eq5468 -- forward demodulation 5468,5214
  have eq5768 (X1 X2 X3 X4 X7 X8 : G) : ((X4 ◇ X7) ◇ X8) = (X4 ◇ (X8 ◇ (((X2 ◇ X3) ◇ X1) ◇ (X7 ◇ (X1 ◇ (X2 ◇ X3)))))) := superpose eq2267 eq5596 -- forward demodulation 5596,2267
  have eq5818 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (X5 ◇ (sK1 ◇ ((X6 ◇ X4) ◇ (X5 ◇ (((X4 ◇ (X2 ◇ X3)) ◇ X0) ◇ ((X6 ◇ (X7 ◇ X3)) ◇ (X0 ◇ (X7 ◇ X2)))))))))) := superpose eq5214 eq5651 -- forward demodulation 5651,5214
  have eq5924 (X2 X3 X4 X7 X8 : G) : ((X4 ◇ X7) ◇ X8) = (X4 ◇ (X8 ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X7))) := superpose eq5598 eq5768 -- forward demodulation 5768,5598
  have eq5968 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (X5 ◇ (sK1 ◇ ((X6 ◇ X4) ◇ (X5 ◇ (((X4 ◇ (X2 ◇ X3)) ◇ (X7 ◇ X2)) ◇ (X6 ◇ (X7 ◇ X3))))))))) := superpose eq5598 eq5818 -- forward demodulation 5818,5598
  have eq6071 (X2 X3 X4 X7 X8 : G) : ((X4 ◇ X7) ◇ X8) = (X4 ◇ (X8 ◇ ((X2 ◇ X3) ◇ (X7 ◇ (X3 ◇ X2))))) := superpose eq5214 eq5924 -- forward demodulation 5924,5214
  have eq6107 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (X5 ◇ (sK1 ◇ ((X6 ◇ X4) ◇ (X5 ◇ ((X4 ◇ (X2 ◇ X3)) ◇ ((X6 ◇ (X7 ◇ X3)) ◇ (X2 ◇ X7))))))))) := superpose eq5214 eq5968 -- forward demodulation 5968,5214
  have eq6199 (X2 X4 X7 X8 : G) : ((X4 ◇ X7) ◇ X8) = (X4 ◇ (X8 ◇ ((X2 ◇ X2) ◇ X7))) := superpose eq5598 eq6071 -- forward demodulation 6071,5598
  have eq6235 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (X5 ◇ (sK1 ◇ ((X6 ◇ X4) ◇ (X5 ◇ (X4 ◇ (((X6 ◇ (X7 ◇ X3)) ◇ (X2 ◇ X7)) ◇ (X3 ◇ X2))))))))) := superpose eq5214 eq6107 -- forward demodulation 6107,5214
  have eq6343 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (X5 ◇ (sK1 ◇ ((X6 ◇ (((X6 ◇ (X7 ◇ X3)) ◇ (X2 ◇ X7)) ◇ (X3 ◇ X2))) ◇ X5))))) := superpose eq5598 eq6235 -- forward demodulation 6235,5598
  have eq6436 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (X5 ◇ (sK1 ◇ (X6 ◇ (X5 ◇ ((X3 ◇ X2) ◇ ((X6 ◇ (X7 ◇ X3)) ◇ (X2 ◇ X7))))))))) := superpose eq5214 eq6343 -- forward demodulation 6343,5214
  have eq6518 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (X5 ◇ (sK1 ◇ (X6 ◇ (X5 ◇ ((X3 ◇ X7) ◇ (X6 ◇ (X7 ◇ X3))))))))) := superpose eq5598 eq6436 -- forward demodulation 6436,5598
  have eq6587 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (X5 ◇ (sK1 ◇ (X6 ◇ (X5 ◇ ((X3 ◇ X3) ◇ X6))))))) := superpose eq5598 eq6518 -- forward demodulation 6518,5598
  have eq6644 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ (X5 ◇ (sK1 ◇ ((X6 ◇ X6) ◇ X5))))) := superpose eq6199 eq6587 -- forward demodulation 6587,6199
  have eq6684 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0) ◇ ((X5 ◇ X5) ◇ sK1))) := superpose eq6199 eq6644 -- forward demodulation 6644,6199
  have eq6718 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5) ◇ sK0)) := superpose eq6199 eq6684 -- forward demodulation 6684,6199
  have eq6750 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK0 ◇ ((((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)))) ◇ X5)) := superpose eq2260 eq6718 -- forward demodulation 6718,2260
  have eq6779 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK0 ◇ (((X5 ◇ (X4 ◇ X6)) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4)) ◇ (X5 ◇ (((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)) ◇ X6)))) := superpose eq5002 eq6750 -- forward demodulation 6750,5002
  have eq6806 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK0 ◇ ((X5 ◇ (X4 ◇ X6)) ◇ ((X5 ◇ (((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)) ◇ X6)) ◇ (X4 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)))))) := superpose eq5214 eq6779 -- forward demodulation 6779,5214
  have eq6828 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK0 ◇ (X5 ◇ (((X5 ◇ (((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)) ◇ X6)) ◇ (X4 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)))) ◇ (X6 ◇ X4)))) := superpose eq5214 eq6806 -- forward demodulation 6806,5214
  have eq6848 (X0 X1 X2 X3 X5 X6 X7 : G) : sK0 ≠ (sK0 ◇ ((X5 ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X6)) ◇ (X5 ◇ (((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)) ◇ X6)))) := superpose eq4247 eq6828 -- forward demodulation 6828,4247
  have eq6868 (X0 X1 X2 X3 X5 X6 X7 : G) : sK0 ≠ (sK0 ◇ (X5 ◇ ((X5 ◇ (((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7)) ◇ X6)) ◇ (X6 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)))))) := superpose eq5214 eq6848 -- forward demodulation 6848,5214
  have eq6884 (X0 X1 X2 X3 X5 X6 X7 : G) : sK0 ≠ (sK0 ◇ (X5 ◇ (X5 ◇ ((X6 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) ◇ (X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7))))))) := superpose eq5214 eq6868 -- forward demodulation 6868,5214
  have eq6900 (X0 X1 X2 X3 X5 X6 X7 : G) : sK0 ≠ (sK0 ◇ (X5 ◇ (X5 ◇ (X6 ◇ ((X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7))) ◇ ((X3 ◇ X1) ◇ (X0 ◇ (X1 ◇ X2)))))))) := superpose eq5214 eq6884 -- forward demodulation 6884,5214
  have eq6916 (X0 X2 X3 X5 X6 X7 : G) : sK0 ≠ (sK0 ◇ (X5 ◇ (X5 ◇ (X6 ◇ ((X6 ◇ ((X0 ◇ (X7 ◇ X2)) ◇ (X3 ◇ X7))) ◇ ((X3 ◇ X2) ◇ X0)))))) := superpose eq5598 eq6900 -- forward demodulation 6900,5598
  have eq6932 (X0 X2 X3 X5 X6 X7 : G) : sK0 ≠ (sK0 ◇ (X5 ◇ (X5 ◇ (X6 ◇ (X6 ◇ (((X3 ◇ X2) ◇ X0) ◇ ((X3 ◇ X7) ◇ (X0 ◇ (X7 ◇ X2))))))))) := superpose eq5214 eq6916 -- forward demodulation 6916,5214
  have eq6948 (X5 X6 : G) : sK0 ≠ (sK0 ◇ (X5 ◇ (X5 ◇ (X6 ◇ X6)))) := superpose eq5281 eq6932 -- forward demodulation 6932,5281
  have eq6963 (X5 : G) : sK0 ≠ (sK0 ◇ (X5 ◇ X5)) := superpose eq2222 eq6948 -- forward demodulation 6948,2222
  subsumption eq6963 eq2222

theorem Equation42323216_implies_Equation71558182 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation71558182 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73169267 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73169267 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation42323216_implies_Equation69581778
#print axioms HNAllLaws.Equation69581832_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation69581832
#print axioms HNAllLaws.Equation69581861_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation69581861
#print axioms HNAllLaws.Equation70970200_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation70970200
#print axioms HNAllLaws.Equation70973958_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation70973958
#print axioms HNAllLaws.Equation42323216_implies_Equation70978107
#print axioms HNAllLaws.Equation70978190_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation70978190
#print axioms HNAllLaws.Equation42323216_implies_Equation71557731
#print axioms HNAllLaws.Equation71558182_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation71558182
#print axioms HNAllLaws.Equation42323216_implies_Equation73169267
