import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation105881840_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation105881840 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ X3) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq10 (X0 X1 X2 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X2)))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq19 (X0 X1 X2 X3 X4 : G) : (((X3 ◇ X3) ◇ X3) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X3 ◇ X0))) = ((((X1 ◇ X1) ◇ X0) ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4)) := superpose eq10 eq6 -- superposition 6,10
  have eq3810 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ X0) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ sK0)))) := superpose eq19 eq7 -- superposition 7,19
  subsumption eq3810 eq10

theorem Equation42323216_implies_Equation105881840 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation105881840 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation105882007_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation105882007 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ X3) ◇ (((X3 ◇ X3) ◇ X2) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ X3) ◇ X4) = ((((X1 ◇ X1) ◇ X0) ◇ X5) ◇ (((X5 ◇ X5) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ X4)) ◇ X5)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ X3) ◇ (((X3 ◇ X3) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0))) ◇ X2)) ◇ X3)) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 : G) : (X0 ◇ (((((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X0) ◇ (X1 ◇ X2)) ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X0) ◇ (X1 ◇ X2))) ◇ X1) ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X0) ◇ (X1 ◇ X2)))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq25 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0))) ◇ X3)) ◇ X1) = ((((X4 ◇ X4) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0))) ◇ X5) ◇ (((X5 ◇ X5) ◇ (X0 ◇ X1)) ◇ X5)) := superpose eq6 eq8 -- superposition 8,6
  have eq28 (X0 X1 X2 X3 X4 : G) : (((((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X0) ◇ (X1 ◇ X2)) ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X0) ◇ (X1 ◇ X2))) ◇ X1) ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X0) ◇ (X1 ◇ X2))) = ((((X3 ◇ X3) ◇ X2) ◇ X4) ◇ (((X4 ◇ X4) ◇ X0) ◇ X4)) := superpose eq6 eq8 -- superposition 8,6
  have eq36 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X5) ◇ X1)) ◇ X6)) ◇ X2)) ◇ (((X6 ◇ X6) ◇ X4) ◇ X6)) = X5 := superpose eq8 eq6 -- superposition 6,8
  have eq39 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X6 ◇ X6) ◇ ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X1)) ◇ X5)) ◇ X2))) ◇ X7) ◇ (((X7 ◇ X7) ◇ ((X5 ◇ X5) ◇ X4)) ◇ X7)) = X5 := superpose eq8 eq6 -- superposition 6,8
  have eq61 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2)))) ◇ X2) = ((((X3 ◇ X3) ◇ X1) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X2)) := superpose eq9 eq8 -- superposition 8,9
  have eq63 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X3) ◇ (((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2))) ◇ X1))) ◇ X3)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq195 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0))) ◇ X4) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X5)) ◇ X4)) ◇ (((X5 ◇ X5) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0)))) ◇ X5)) = X3 := superpose eq6 eq36 -- superposition 36,6
  have eq408 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0))) ◇ X3)) = (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0))) ◇ X4) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X5)) ◇ X4)) ◇ (((X5 ◇ X5) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0)))) ◇ X5)) := superpose eq63 eq36 -- superposition 36,63
  have eq434 (X0 X2 X3 : G) : ((X0 ◇ X0) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0))) ◇ X3)) = X3 := superpose eq195 eq408 -- forward demodulation 408,195
  have eq467 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X2)) = ((X2 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq434 eq9 -- superposition 9,434
  have eq720 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X2 ◇ X3)) = (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X3)) := superpose eq467 eq467 -- superposition 467,467
  have eq746 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X2)) = ((X3 ◇ X3) ◇ (X1 ◇ X2)) := superpose eq467 eq467 -- superposition 467,467
  have eq759 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X0))) := superpose eq467 eq434 -- superposition 434,467
  have eq768 (X0 X1 X2 X3 X4 X5 : G) : (((X2 ◇ X2) ◇ X3) ◇ X2) = (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ (((X5 ◇ X5) ◇ (X3 ◇ (X4 ◇ X4))) ◇ X2)) ◇ (X1 ◇ X0))) := superpose eq467 eq8 -- superposition 8,467
  have eq774 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ X2) ◇ (X1 ◇ X0))) = X2 := superpose eq467 eq6 -- superposition 6,467
  have eq932 (X2 X3 X4 X5 : G) : (((X2 ◇ X2) ◇ X3) ◇ X2) = (((X5 ◇ X5) ◇ (X3 ◇ (X4 ◇ X4))) ◇ X2) := superpose eq774 eq768 -- forward demodulation 768,774
  have eq1304 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2))) := superpose eq746 eq434 -- superposition 434,746
  have eq1324 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) ◇ X2)) = X2 := superpose eq746 eq434 -- superposition 434,746
  have eq1518 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) = ((((X1 ◇ X1) ◇ X0) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) := superpose eq759 eq61 -- superposition 61,759
  have eq1525 (X0 X1 X3 : G) : (X0 ◇ X1) = (((X0 ◇ X1) ◇ X3) ◇ (((X3 ◇ X3) ◇ (X1 ◇ X1)) ◇ X3)) := superpose eq759 eq6 -- superposition 6,759
  have eq1571 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) := superpose eq1525 eq1518 -- forward demodulation 1518,1525
  have eq1694 (X0 X2 X3 : G) : (X0 ◇ X0) = (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ X2) := superpose eq39 eq6 -- superposition 6,39
  have eq1741 (X0 X2 X3 : G) : (X0 ◇ X0) = (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ (X2 ◇ (X0 ◇ X0)))) ◇ X2) := superpose eq932 eq1694 -- forward demodulation 1694,932
  have eq1744 (X0 X2 : G) : (X0 ◇ X0) = ((X2 ◇ (X0 ◇ X0)) ◇ X2) := superpose eq1304 eq1741 -- forward demodulation 1741,1304
  have eq1756 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq1744 eq1744 -- superposition 1744,1744
  have eq1779 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq1744 eq746 -- superposition 746,1744
  have eq1806 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq1304 eq1756 -- forward demodulation 1756,1304
  have eq2072 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X3)) = X3 := superpose eq1806 eq434 -- superposition 434,1806
  have eq2104 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1806 eq7 -- superposition 7,1806
  have eq4018 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ X1) = ((((X4 ◇ X4) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X3))) ◇ X5) ◇ (((X5 ◇ X5) ◇ (X3 ◇ X1)) ◇ X5)) := superpose eq2072 eq25 -- superposition 25,2072
  have eq4402 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1))) ◇ ((((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ X0)) ◇ (X0 ◇ (X1 ◇ X1))) ◇ sK0) ◇ sK2) ◇ ((((((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1))) ◇ ((((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ X0)) ◇ (X0 ◇ (X1 ◇ X1))) ◇ sK1) ◇ sK2))) := superpose eq25 eq2104 -- superposition 2104,25
  have eq4425 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ (X0 ◇ (X1 ◇ X1))) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ (X0 ◇ (X1 ◇ X1))) ◇ sK1) ◇ sK2))) := superpose eq1324 eq4402 -- forward demodulation 4402,1324
  have eq4430 (X0 X1 X3 X5 : G) : (X0 ◇ X1) = (((X0 ◇ X3) ◇ X5) ◇ (((X5 ◇ X5) ◇ (X3 ◇ X1)) ◇ X5)) := superpose eq1304 eq4018 -- forward demodulation 4018,1304
  have eq4449 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) ◇ X2)) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) ◇ X4) ◇ (((X4 ◇ X4) ◇ (X3 ◇ (X5 ◇ X5))) ◇ X4))) ◇ sK0) ◇ sK2) ◇ ((((((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) ◇ X2)) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) ◇ X4) ◇ (((X4 ◇ X4) ◇ (X3 ◇ (X5 ◇ X5))) ◇ X4))) ◇ sK1) ◇ sK2))) := superpose eq25 eq4425 -- superposition 4425,25
  have eq4483 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) ◇ X2)) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) ◇ X4) ◇ (((X4 ◇ X4) ◇ X3) ◇ X4))) ◇ sK0) ◇ sK2) ◇ ((((((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) ◇ X2)) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) ◇ X4) ◇ (((X4 ◇ X4) ◇ X3) ◇ X4))) ◇ sK1) ◇ sK2))) := superpose eq932 eq4449 -- forward demodulation 4449,932
  have eq4504 (X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) ◇ X2)) ◇ (((X2 ◇ X3) ◇ X4) ◇ (((X4 ◇ X4) ◇ X3) ◇ X4))) ◇ sK0) ◇ sK2) ◇ ((((((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X3))) ◇ X2)) ◇ (((X2 ◇ X3) ◇ X4) ◇ (((X4 ◇ X4) ◇ X3) ◇ X4))) ◇ sK1) ◇ sK2))) := superpose eq1304 eq4483 -- forward demodulation 4483,1304
  have eq4519 (X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ (((X2 ◇ X3) ◇ X4) ◇ (((X4 ◇ X4) ◇ X3) ◇ X4))) ◇ sK0) ◇ sK2) ◇ (((X2 ◇ (((X2 ◇ X3) ◇ X4) ◇ (((X4 ◇ X4) ◇ X3) ◇ X4))) ◇ sK1) ◇ sK2))) := superpose eq1324 eq4504 -- forward demodulation 4504,1324
  have eq6683 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ (((X1 ◇ X2) ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3))) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ (((X1 ◇ X2) ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3))) ◇ sK1) ◇ sK2))) := superpose eq1806 eq4519 -- superposition 4519,1806
  have eq10645 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((sK1 ◇ sK1) ◇ ((((sK1 ◇ sK1) ◇ (sK1 ◇ sK1)) ◇ (X1 ◇ sK1)) ◇ (((sK1 ◇ sK1) ◇ (sK1 ◇ sK1)) ◇ (X1 ◇ sK1)))) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ X1) ◇ sK1) ◇ ((((sK1 ◇ sK1) ◇ (sK1 ◇ sK1)) ◇ (X1 ◇ sK1)) ◇ sK1)) ◇ sK2))) := superpose eq61 eq6683 -- superposition 6683,61
  have eq10646 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((sK1 ◇ sK1) ◇ (((sK1 ◇ sK1) ◇ (X1 ◇ sK1)) ◇ ((sK1 ◇ sK1) ◇ (X1 ◇ sK1)))) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ X1) ◇ sK1) ◇ (((sK1 ◇ sK1) ◇ (X1 ◇ sK1)) ◇ sK1)) ◇ sK2))) := superpose eq720 eq10645 -- forward demodulation 10645,720
  have eq10698 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((sK1 ◇ sK1) ◇ (((sK1 ◇ sK1) ◇ (X1 ◇ sK1)) ◇ ((sK1 ◇ sK1) ◇ (X1 ◇ sK1)))) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq4430 eq10646 -- forward demodulation 10646,4430
  have eq10721 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((((sK1 ◇ sK1) ◇ (X1 ◇ sK1)) ◇ ((sK1 ◇ sK1) ◇ (X1 ◇ sK1))) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1779 eq10698 -- forward demodulation 10698,1779
  have eq10727 (X0 : G) : sK0 ≠ (sK1 ◇ (((((sK0 ◇ sK0) ◇ (sK0 ◇ sK0)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1571 eq10721 -- forward demodulation 10721,1571
  have eq10730 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1779 eq10727 -- forward demodulation 10727,1779
  have eq11653 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq1806 eq10730 -- superposition 10730,1806
  have eq15360 (X0 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ sK0) ◇ (X0 ◇ sK0)) ◇ sK1) ◇ (X0 ◇ sK0)) ◇ ((((X0 ◇ sK0) ◇ (X0 ◇ sK0)) ◇ sK1) ◇ (X0 ◇ sK0))) ◇ X0) ◇ ((((X0 ◇ sK0) ◇ (X0 ◇ sK0)) ◇ sK1) ◇ (X0 ◇ sK0)))) := superpose eq28 eq11653 -- superposition 11653,28
  subsumption eq15360 eq10

theorem Equation42323216_implies_Equation105882007 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation105882007 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation105882220_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation105882220 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ X4) ◇ (((X5 ◇ X5) ◇ ((X3 ◇ X3) ◇ X2)) ◇ X4)) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (((X4 ◇ X4) ◇ X1) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X1 ◇ X2)))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ (((X4 ◇ X4) ◇ X0) ◇ X2)) ◇ X0) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq19 (X0 X1 X2 X3 : G) : (X1 ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X0)) = X1 := superpose eq6 eq10 -- superposition 10,6
  have eq50 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq12 eq19 -- superposition 19,12
  have eq119 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X4)) = ((X4 ◇ X5) ◇ (X0 ◇ X5)) := superpose eq6 eq9 -- superposition 9,6
  have eq137 (X0 X1 X2 X3 X4 X5 X6 : G) : (X6 ◇ ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ X6))) ◇ X2))) = X1 := superpose eq9 eq10 -- superposition 10,9
  have eq151 (X0 X1 X2 X3 X4 X5 X6 : G) : (X6 ◇ X6) = ((X0 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ X0)))) ◇ X1)) := superpose eq9 eq19 -- superposition 19,9
  have eq176 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X2)) = (X2 ◇ X1) := superpose eq9 eq19 -- superposition 19,9
  have eq219 (X0 X1 X3 X4 X5 X6 : G) : (X6 ◇ X6) = ((X0 ◇ X1) ◇ ((((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ X0)) ◇ (X3 ◇ X3)) ◇ X1)) := superpose eq176 eq151 -- forward demodulation 151,176
  have eq233 (X0 X1 X2 X4 X5 X6 : G) : (X6 ◇ ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ ((((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X4)) ◇ X2))) = X1 := superpose eq176 eq137 -- forward demodulation 137,176
  have eq248 (X0 X2 X3 X4 X5 : G) : ((X4 ◇ X5) ◇ (X0 ◇ X5)) = (X4 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq176 eq119 -- forward demodulation 119,176
  have eq302 (X0 X1 X4 X5 X6 : G) : (X6 ◇ X6) = ((X0 ◇ X1) ◇ (((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ X0)) ◇ X1)) := superpose eq50 eq219 -- forward demodulation 219,50
  have eq316 (X0 X1 X2 X5 X6 : G) : (X6 ◇ ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ (((X5 ◇ X5) ◇ X6) ◇ X2))) = X1 := superpose eq50 eq233 -- forward demodulation 233,50
  have eq328 (X0 X3 X4 X5 : G) : ((X4 ◇ X5) ◇ (X0 ◇ X5)) = (X4 ◇ (X0 ◇ (X3 ◇ X3))) := superpose eq176 eq248 -- forward demodulation 248,176
  have eq370 (X0 X1 X5 X6 : G) : (X6 ◇ X6) = ((X0 ◇ X1) ◇ ((X0 ◇ (X5 ◇ X5)) ◇ X1)) := superpose eq176 eq302 -- forward demodulation 302,176
  have eq385 (X0 X4 X5 : G) : (X4 ◇ X0) = ((X4 ◇ X5) ◇ (X0 ◇ X5)) := superpose eq50 eq328 -- forward demodulation 328,50
  have eq418 (X0 X1 X6 : G) : (X6 ◇ X6) = ((X0 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq50 eq370 -- forward demodulation 370,50
  have eq446 (X0 X6 : G) : (X0 ◇ X0) = (X6 ◇ X6) := superpose eq385 eq418 -- forward demodulation 418,385
  have eq1199 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq446 eq7 -- superposition 7,446
  subsumption eq1199 eq316

theorem Equation42323216_implies_Equation105882220 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation105882220 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation110519688_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation110519688 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X0 ◇ X3)))) ◇ ((X3 ◇ X0) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq10 (X0 X1 : G) : (X0 ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq13 (X0 X1 X2 : G) : ((X1 ◇ X0) ◇ X2) = (((X1 ◇ X0) ◇ X2) ◇ (X0 ◇ X0)) := superpose eq6 eq10 -- superposition 10,6
  have eq17 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq10 eq6 -- superposition 6,10
  have eq20 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X2) ◇ (((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0)))) := superpose eq10 eq13 -- superposition 13,10
  have eq23 (X0 X1 : G) : (X0 ◇ X1) = ((X0 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq10 eq13 -- superposition 13,10
  have eq24 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ X2) = (((X0 ◇ X1) ◇ X2) ◇ (X2 ◇ X2)) := superpose eq13 eq13 -- superposition 13,13
  have eq33 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X2) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) := superpose eq24 eq20 -- forward demodulation 20,24
  have eq38 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = ((X1 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq23 eq23 -- superposition 23,23
  have eq40 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq23 eq10 -- superposition 10,23
  have eq54 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)) = X0 := superpose eq40 eq6 -- superposition 6,40
  have eq63 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq40 eq17 -- superposition 17,40
  have eq67 (X0 X1 X2 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X2)) := superpose eq17 eq6 -- superposition 6,17
  have eq75 (X0 X1 X2 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ (X0 ◇ X0)) ◇ X2)) := superpose eq38 eq67 -- forward demodulation 67,38
  have eq80 (X0 X1 X2 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X0 ◇ X2)) := superpose eq40 eq75 -- forward demodulation 75,40
  have eq273 (X0 X1 : G) : ((X1 ◇ X0) ◇ (X1 ◇ X0)) = ((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) := superpose eq33 eq80 -- superposition 80,33
  have eq318 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X0) ◇ (X1 ◇ X0)) := superpose eq33 eq273 -- forward demodulation 273,33
  have eq346 (X0 X1 X2 : G) : (X0 ◇ X0) = (((X1 ◇ X0) ◇ X2) ◇ ((X1 ◇ X0) ◇ X2)) := superpose eq6 eq318 -- superposition 318,6
  have eq390 (X0 X2 : G) : (X0 ◇ X0) = (X2 ◇ X2) := superpose eq318 eq346 -- forward demodulation 346,318
  have eq451 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq390 eq63 -- superposition 63,390
  have eq457 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ X2)) = X3 := superpose eq390 eq6 -- superposition 6,390
  have eq473 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq390 eq10 -- superposition 10,390
  have eq477 (X0 X2 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq390 eq13 -- superposition 13,390
  have eq483 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X2)) = X3 := superpose eq473 eq457 -- forward demodulation 457,473
  have eq518 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2)) = X0 := superpose eq473 eq6 -- superposition 6,473
  have eq548 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2)) = X0 := superpose eq473 eq518 -- forward demodulation 518,473
  have eq568 (X0 X1 : G) : ((X1 ◇ X0) ◇ (X0 ◇ (X0 ◇ X1))) = ((((X0 ◇ (X0 ◇ X1)) ◇ (X0 ◇ (X0 ◇ X1))) ◇ ((X0 ◇ (X0 ◇ X1)) ◇ (X0 ◇ (X0 ◇ X1)))) ◇ X0) := superpose eq6 eq451 -- superposition 451,6
  have eq577 (X0 X1 X2 : G) : ((X0 ◇ (X0 ◇ X1)) ◇ ((X1 ◇ X0) ◇ (X2 ◇ X2))) = X0 := superpose eq451 eq6 -- superposition 6,451
  have eq603 (X0 X1 : G) : ((X0 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X0 := superpose eq473 eq577 -- forward demodulation 577,473
  have eq604 (X0 X1 : G) : ((X1 ◇ X0) ◇ (X0 ◇ (X0 ◇ X1))) = (((X0 ◇ (X0 ◇ X1)) ◇ (X0 ◇ (X0 ◇ X1))) ◇ X0) := superpose eq24 eq568 -- forward demodulation 568,24
  have eq608 (X0 X1 : G) : ((X1 ◇ X0) ◇ (X0 ◇ (X0 ◇ X1))) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ X0) := superpose eq318 eq604 -- forward demodulation 604,318
  have eq609 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = ((X1 ◇ X0) ◇ (X0 ◇ (X0 ◇ X1))) := superpose eq318 eq608 -- forward demodulation 608,318
  have eq681 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) = X0 := superpose eq473 eq603 -- superposition 603,473
  have eq779 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X1)) = X1 := superpose eq390 eq681 -- superposition 681,390
  have eq953 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ X2) ◇ X0) := superpose eq779 eq451 -- superposition 451,779
  have eq1828 (X0 X1 X2 X3 : G) : (X0 ◇ X3) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X0)))) := superpose eq80 eq54 -- superposition 54,80
  have eq1991 (X0 X1 X3 : G) : (X0 ◇ X3) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X3 ◇ X0)) := superpose eq779 eq1828 -- forward demodulation 1828,779
  have eq2009 (X0 X1 X3 : G) : (X0 ◇ X3) = ((X1 ◇ X1) ◇ (X3 ◇ X0)) := superpose eq477 eq1991 -- forward demodulation 1991,477
  have eq2083 (X0 X1 : G) : ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X0 := superpose eq2009 eq54 -- superposition 54,2009
  have eq2086 (X0 X1 X2 : G) : (((X0 ◇ (X0 ◇ X1)) ◇ X2) ◇ ((X1 ◇ X0) ◇ X2)) = X0 := superpose eq2009 eq6 -- superposition 6,2009
  have eq2097 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ ((X1 ◇ X0) ◇ X3)) ◇ (X0 ◇ X1)) = X3 := superpose eq2009 eq54 -- superposition 54,2009
  have eq2177 (X0 X1 X3 : G) : ((X3 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X3 := superpose eq2009 eq2097 -- forward demodulation 2097,2009
  have eq2337 (X0 X1 X2 : G) : ((X2 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X2 := superpose eq953 eq2083 -- superposition 2083,953
  have eq7275 (X0 X1 X2 X3 : G) : (X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X1 ◇ X1) ◇ X0))) = X3 := superpose eq483 eq548 -- superposition 548,483
  have eq10006 (X0 X1 X2 : G) : (X0 ◇ X1) = ((((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X2) ◇ (((X1 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) ◇ X2)) := superpose eq609 eq2086 -- superposition 2086,609
  have eq10524 (X0 X1 X2 : G) : (X0 ◇ X1) = ((((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X2) ◇ (X1 ◇ X2)) := superpose eq2177 eq10006 -- forward demodulation 10006,2177
  have eq10660 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X0 ◇ X2) ◇ (X1 ◇ X2)) := superpose eq2337 eq10524 -- forward demodulation 10524,2337
  have eq10924 : sK0 ≠ (sK1 ◇ (((sK1 ◇ sK1) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq10660 eq7 -- superposition 7,10660
  subsumption eq10924 eq7275

theorem Equation42323216_implies_Equation110519688 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation110519688 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation110520065_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation110520065 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X1 ◇ X3)))) ◇ ((X3 ◇ X1) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X1 ◇ X3)))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X1 ◇ X3))))) ◇ (X4 ◇ (X5 ◇ X0))) ◇ ((((X3 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X1 ◇ X3))))) ◇ X4)) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (X4 ◇ (X0 ◇ (X2 ◇ X1)))) = ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ (X1 ◇ X2)) ◇ X3)) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X2) = (((X1 ◇ X1) ◇ X0) ◇ ((X3 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X3) ◇ (X0 ◇ (X2 ◇ X4)))))) := superpose eq6 eq6 -- superposition 6,6
  have eq13 (X0 X1 X2 X3 X5 : G) : (((X2 ◇ (X0 ◇ (X1 ◇ X3))) ◇ (X2 ◇ (X0 ◇ (X1 ◇ X3)))) ◇ (((X3 ◇ X1) ◇ X2) ◇ ((X5 ◇ X0) ◇ ((X2 ◇ (X0 ◇ (X1 ◇ X3))) ◇ (X1 ◇ X1))))) = X5 := superpose eq9 eq8 -- forward demodulation 8,9
  have eq25 (X0 X1 X2 : G) : (((X2 ◇ X2) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X2)) = (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X1))) := superpose eq10 eq10 -- superposition 10,10
  have eq26 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X0 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) := superpose eq10 eq6 -- superposition 6,10
  have eq35 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (((X4 ◇ X5) ◇ ((X1 ◇ X1) ◇ ((X5 ◇ X4) ◇ (X6 ◇ (X1 ◇ X0))))) ◇ (X2 ◇ X7)))) = ((((X7 ◇ X2) ◇ (X7 ◇ X2)) ◇ (X0 ◇ X1)) ◇ ((X3 ◇ (X7 ◇ X2)) ◇ ((X5 ◇ X5) ◇ X6))) := superpose eq10 eq9 -- superposition 9,10
  have eq37 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X4) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X0)))) ◇ (X2 ◇ X2)))) = ((X0 ◇ X1) ◇ ((X3 ◇ (X2 ◇ X2)) ◇ (X4 ◇ X2))) := superpose eq10 eq9 -- superposition 9,10
  have eq49 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ ((X3 ◇ X0) ◇ X1)) ◇ (X0 ◇ X3)))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq72 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ ((X3 ◇ X1) ◇ X2)) ◇ (X1 ◇ X3))) ◇ ((X4 ◇ X0) ◇ (X1 ◇ X1)))) = X4 := superpose eq49 eq49 -- superposition 49,49
  have eq80 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (((X0 ◇ ((X3 ◇ (X4 ◇ X1)) ◇ X5)) ◇ ((X4 ◇ X1) ◇ X3)) ◇ (X1 ◇ X4)))) = (X0 ◇ ((X2 ◇ (X4 ◇ X1)) ◇ X5)) := superpose eq49 eq9 -- superposition 9,49
  have eq571 (X0 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) := superpose eq72 eq49 -- superposition 49,72
  have eq607 (X0 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq25 eq571 -- forward demodulation 571,25
  have eq786 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq607 eq26 -- superposition 26,607
  have eq1227 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ (X0 ◇ X0)))) = (((X0 ◇ X0) ◇ (X3 ◇ X2)) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ X3)) := superpose eq786 eq9 -- superposition 9,786
  have eq1234 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0)) = X1 := superpose eq786 eq6 -- superposition 6,786
  have eq1261 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X1 ◇ X1)) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0)))) := superpose eq786 eq25 -- superposition 25,786
  have eq1301 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ ((X2 ◇ (((X0 ◇ X0) ◇ ((X3 ◇ X1) ◇ X2)) ◇ (X1 ◇ X3))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1)))) := superpose eq786 eq72 -- superposition 72,786
  have eq2094 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ X0)) := superpose eq1234 eq49 -- superposition 49,1234
  have eq2294 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (X0 ◇ X0))) = ((X0 ◇ X0) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq1234 eq37 -- superposition 37,1234
  have eq2531 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ (X0 ◇ X0)) ◇ X1) ◇ (X0 ◇ X0)) = (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ X4) ◇ (X3 ◇ (X0 ◇ X0)))))) := superpose eq2094 eq10 -- superposition 10,2094
  have eq2538 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ (X0 ◇ X0)) ◇ X1) ◇ (X0 ◇ X0)) = (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X2) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X4) ◇ (X3 ◇ (X0 ◇ X0)))))) := superpose eq786 eq2531 -- forward demodulation 2531,786
  have eq2555 (X0 X1 : G) : (X0 ◇ X0) = (((X1 ◇ (X0 ◇ X0)) ◇ X1) ◇ (X0 ◇ X0)) := superpose eq10 eq2538 -- forward demodulation 2538,10
  have eq2586 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (X0 ◇ X0))) = (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0)) := superpose eq2555 eq49 -- superposition 49,2555
  have eq2610 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (((X0 ◇ X0) ◇ ((X3 ◇ X1) ◇ X2)) ◇ (X1 ◇ X3))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1)))) = ((X4 ◇ (X0 ◇ X0)) ◇ X4) := superpose eq2555 eq72 -- superposition 72,2555
  have eq2611 (X0 X4 : G) : (X0 ◇ X0) = ((X4 ◇ (X0 ◇ X0)) ◇ X4) := superpose eq1301 eq2610 -- forward demodulation 2610,1301
  have eq2674 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq2611 eq2611 -- superposition 2611,2611
  have eq2684 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ (X0 ◇ X0)))) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X0)) := superpose eq2611 eq9 -- superposition 9,2611
  have eq2738 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X3)))) = (((X3 ◇ X1) ◇ X2) ◇ (X0 ◇ X0)) := superpose eq2611 eq49 -- superposition 49,2611
  have eq2763 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ (X0 ◇ X0)))) := superpose eq786 eq2684 -- forward demodulation 2684,786
  have eq2778 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X0))) = ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ (X0 ◇ X0)))) := superpose eq2586 eq2763 -- forward demodulation 2763,2586
  have eq2797 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) = ((X2 ◇ X2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X2))) := superpose eq25 eq2674 -- superposition 2674,25
  have eq2819 (X0 X1 : G) : (X1 ◇ X1) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0)))) := superpose eq2674 eq10 -- superposition 10,2674
  have eq2820 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ ((X0 ◇ ((X2 ◇ (X0 ◇ X0)) ◇ X1)) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (X0 ◇ X0))) = X0 := superpose eq2674 eq72 -- superposition 72,2674
  have eq2826 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)))) = X2 := superpose eq2674 eq72 -- superposition 72,2674
  have eq2828 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))))) = X2 := superpose eq2674 eq13 -- superposition 13,2674
  have eq2850 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))))) = X2 := superpose eq786 eq2828 -- forward demodulation 2828,786
  have eq2852 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))))) = X2 := superpose eq1227 eq2826 -- forward demodulation 2826,1227
  have eq2855 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ ((X0 ◇ ((X2 ◇ (X0 ◇ X0)) ◇ X1)) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (X0 ◇ X0))) = X0 := superpose eq786 eq2820 -- forward demodulation 2820,786
  have eq2856 (X0 X1 : G) : (X1 ◇ X1) = (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X1 ◇ X1)) := superpose eq1261 eq2819 -- forward demodulation 2819,1261
  have eq2867 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) = ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2)))) := superpose eq2778 eq2797 -- forward demodulation 2797,2778
  have eq2873 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) = X2 := superpose eq2738 eq2850 -- forward demodulation 2850,2738
  have eq2874 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) = X2 := superpose eq2738 eq2852 -- forward demodulation 2852,2738
  have eq2876 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (((X0 ◇ ((X2 ◇ (X0 ◇ X0)) ◇ X1)) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X0 ◇ X0)))) = X0 := superpose eq2778 eq2855 -- forward demodulation 2855,2778
  have eq2877 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) := superpose eq2586 eq2856 -- forward demodulation 2856,2586
  have eq2887 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X0)) := superpose eq2738 eq2867 -- forward demodulation 2867,2738
  have eq2890 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) = X2 := superpose eq786 eq2873 -- forward demodulation 2873,786
  have eq2891 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0)))) = X2 := superpose eq2778 eq2874 -- forward demodulation 2874,2778
  have eq2893 (X0 X1 : G) : (X0 ◇ ((X1 ◇ (X0 ◇ X0)) ◇ X1)) = X0 := superpose eq80 eq2876 -- forward demodulation 2876,80
  have eq2894 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq2294 eq2877 -- forward demodulation 2877,2294
  have eq2900 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X0)) := superpose eq2586 eq2887 -- forward demodulation 2887,2586
  have eq2903 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) = X2 := superpose eq2778 eq2890 -- forward demodulation 2890,2778
  have eq2904 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq2611 eq2893 -- forward demodulation 2893,2611
  have eq2905 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X0 ◇ (X0 ◇ (X1 ◇ X1)))) := superpose eq2778 eq2894 -- forward demodulation 2894,2778
  have eq2910 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (X1 ◇ (X0 ◇ X0)))) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X0)) := superpose eq2778 eq2900 -- forward demodulation 2900,2778
  have eq2913 (X0 X2 : G) : (X2 ◇ (X0 ◇ X0)) = X2 := superpose eq2891 eq2903 -- forward demodulation 2903,2891
  have eq2916 (X0 X1 X2 : G) : (X0 ◇ X0) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X0)) := superpose eq2905 eq2910 -- forward demodulation 2910,2905
  have eq2919 (X0 X1 X2 : G) : (X0 ◇ X0) = ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq2913 eq2916 -- forward demodulation 2916,2913
  have eq2921 (X0 X2 : G) : (X0 ◇ X0) = ((X2 ◇ X2) ◇ (X0 ◇ X0)) := superpose eq2913 eq2919 -- forward demodulation 2919,2913
  have eq2923 (X0 X2 : G) : (X0 ◇ X0) = (X2 ◇ X2) := superpose eq2913 eq2921 -- forward demodulation 2921,2913
  have eq2982 (X0 X1 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X1 ◇ X1)) = (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X1 ◇ X1) ◇ X0)) := superpose eq2904 eq25 -- superposition 25,2904
  have eq3010 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0)) = (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X1 ◇ X1)) := superpose eq2913 eq2982 -- forward demodulation 2982,2913
  have eq3044 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0)) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X1))) := superpose eq2586 eq3010 -- forward demodulation 3010,2586
  have eq3062 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0)) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X1)))) := superpose eq2778 eq3044 -- forward demodulation 3044,2778
  have eq3069 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0)) = X0 := superpose eq2891 eq3062 -- forward demodulation 3062,2891
  have eq3110 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X1))) := superpose eq2913 eq25 -- superposition 25,2913
  have eq3223 (X0 X1 X2 : G) : (X2 ◇ X1) = (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X0)) := superpose eq3069 eq3110 -- forward demodulation 3110,3069
  have eq3256 (X0 X1 X2 : G) : (X2 ◇ X1) = ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X0))) := superpose eq2586 eq3223 -- forward demodulation 3223,2586
  have eq3273 (X0 X1 X2 : G) : (X2 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X2)) := superpose eq2913 eq3256 -- forward demodulation 3256,2913
  have eq3412 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq2923 eq7 -- superposition 7,2923
  have eq3434 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (X1 ◇ X4)))) = ((((X4 ◇ X1) ◇ (X4 ◇ X1)) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ (X4 ◇ X1)) ◇ X3)) := superpose eq2923 eq9 -- superposition 9,2923
  have eq3450 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X1) ◇ (X2 ◇ (X1 ◇ X3)))) = X2 := superpose eq2923 eq6 -- superposition 6,2923
  have eq3468 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X3 ◇ X1) ◇ (X2 ◇ (X1 ◇ X3)))) = X2 := superpose eq3273 eq3450 -- forward demodulation 3450,3273
  have eq3473 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (X1 ◇ X4)))) = ((X0 ◇ X0) ◇ ((X2 ◇ (X4 ◇ X1)) ◇ X3)) := superpose eq3273 eq3434 -- forward demodulation 3434,3273
  have eq3563 (X1 X2 X3 : G) : ((X2 ◇ (X1 ◇ X3)) ◇ (X3 ◇ X1)) = X2 := superpose eq3273 eq3468 -- forward demodulation 3468,3273
  have eq3567 (X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (X1 ◇ X4)))) = (X3 ◇ (X2 ◇ (X4 ◇ X1))) := superpose eq3273 eq3473 -- forward demodulation 3473,3273
  have eq3633 (X1 X2 X3 X4 : G) : (X3 ◇ (X2 ◇ (X4 ◇ X1))) = ((X3 ◇ (X1 ◇ X4)) ◇ X2) := superpose eq3273 eq3567 -- forward demodulation 3567,3273
  have eq4363 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ ((X0 ◇ ((X3 ◇ X1) ◇ X2)) ◇ (X1 ◇ X3))) := superpose eq49 eq3069 -- superposition 3069,49
  have eq4379 (X0 X1 : G) : (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ (X1 ◇ X1)) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X0) := superpose eq3069 eq25 -- superposition 25,3069
  have eq4424 (X0 X1 : G) : (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ (X1 ◇ X1)) = ((X1 ◇ X1) ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq3633 eq4379 -- forward demodulation 4379,3633
  have eq4432 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ (X0 ◇ ((X1 ◇ X3) ◇ (X2 ◇ (X3 ◇ X1))))) := superpose eq3633 eq4363 -- forward demodulation 4363,3633
  have eq4451 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ (X1 ◇ X1)) := superpose eq3273 eq4424 -- forward demodulation 4424,3273
  have eq4472 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((X1 ◇ X1) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) := superpose eq2586 eq4451 -- forward demodulation 4451,2586
  have eq4485 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) := superpose eq2778 eq4472 -- forward demodulation 4472,2778
  have eq4496 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = (((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ X1)) := superpose eq2738 eq4485 -- forward demodulation 4485,2738
  have eq4503 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = ((X0 ◇ X0) ◇ X0) := superpose eq2913 eq4496 -- forward demodulation 4496,2913
  have eq4905 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ (X2 ◇ X4)))) = ((X0 ◇ X1) ◇ ((X3 ◇ (X4 ◇ X2)) ◇ X1)) := superpose eq3273 eq9 -- superposition 9,3273
  have eq5023 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ (X2 ◇ X4)))) = ((X0 ◇ X1) ◇ (X3 ◇ (X1 ◇ (X2 ◇ X4)))) := superpose eq3633 eq4905 -- forward demodulation 4905,3633
  have eq5078 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X1) ◇ (X3 ◇ (X1 ◇ (X2 ◇ X4)))) = ((X0 ◇ (X2 ◇ X4)) ◇ X3) := superpose eq3273 eq5023 -- forward demodulation 5023,3273
  have eq5117 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X1) ◇ (X3 ◇ (X1 ◇ (X2 ◇ X4)))) = (X0 ◇ (X3 ◇ (X4 ◇ X2))) := superpose eq3633 eq5078 -- forward demodulation 5078,3633
  have eq6076 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq4503 eq3412 -- superposition 3412,4503
  have eq6296 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) ◇ sK1) ◇ sK2))) := superpose eq25 eq6076 -- superposition 6076,25
  have eq6306 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (sK1 ◇ (X0 ◇ X0))) ◇ sK2))) := superpose eq3633 eq6296 -- forward demodulation 6296,3633
  have eq6308 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (sK2 ◇ ((X0 ◇ X0) ◇ sK1))))) := superpose eq3633 eq6306 -- forward demodulation 6306,3633
  have eq6310 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (sK1 ◇ (X0 ◇ X0))))) := superpose eq5117 eq6308 -- forward demodulation 6308,5117
  have eq6312 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ ((sK1 ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1))))) := superpose eq3633 eq6310 -- forward demodulation 6310,3633
  have eq6314 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ (sK1 ◇ (X0 ◇ X0))))) := superpose eq3273 eq6312 -- forward demodulation 6312,3273
  have eq6316 (X0 : G) : sK0 ≠ (sK1 ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq3273 eq6314 -- forward demodulation 6314,3273
  have eq6326 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq4503 eq6316 -- superposition 6316,4503
  have eq7326 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ (((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ ((X3 ◇ X2) ◇ (X4 ◇ (X4 ◇ (X3 ◇ X3)))))) ◇ (X0 ◇ X1)))) ◇ sK1))) := superpose eq35 eq6326 -- superposition 6326,35
  have eq7418 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ ((X0 ◇ X0) ◇ (sK1 ◇ ((((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ ((X3 ◇ X2) ◇ (X4 ◇ (X4 ◇ (X3 ◇ X3)))))) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)))))) := superpose eq3633 eq7326 -- forward demodulation 7326,3633
  have eq7425 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ (((((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ ((X3 ◇ X2) ◇ (X4 ◇ (X4 ◇ (X3 ◇ X3)))))) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) ◇ sK1))) := superpose eq3273 eq7418 -- forward demodulation 7418,3273
  have eq7432 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ ((((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ ((X3 ◇ X2) ◇ (X4 ◇ (X4 ◇ (X3 ◇ X3)))))) ◇ (X0 ◇ X1)) ◇ (sK1 ◇ (X0 ◇ X1))))) := superpose eq3633 eq7425 -- forward demodulation 7425,3633
  have eq7439 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ (((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ ((X3 ◇ X2) ◇ (X4 ◇ (X4 ◇ (X3 ◇ X3)))))) ◇ ((sK1 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0))))) := superpose eq3633 eq7432 -- forward demodulation 7432,3633
  have eq7446 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ ((X2 ◇ X3) ◇ (((sK1 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) ◇ (((X3 ◇ X2) ◇ (X4 ◇ (X4 ◇ (X3 ◇ X3)))) ◇ (X4 ◇ X4)))))) := superpose eq3633 eq7439 -- forward demodulation 7439,3633
  have eq7453 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ ((X2 ◇ X3) ◇ ((sK1 ◇ (X0 ◇ X1)) ◇ ((((X3 ◇ X2) ◇ (X4 ◇ (X4 ◇ (X3 ◇ X3)))) ◇ (X4 ◇ X4)) ◇ (X0 ◇ X1)))))) := superpose eq3633 eq7446 -- forward demodulation 7446,3633
  have eq7460 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ ((X2 ◇ X3) ◇ (sK1 ◇ (((((X3 ◇ X2) ◇ (X4 ◇ (X4 ◇ (X3 ◇ X3)))) ◇ (X4 ◇ X4)) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)))))) := superpose eq3633 eq7453 -- forward demodulation 7453,3633
  have eq7467 (X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ ((X2 ◇ X3) ◇ (sK1 ◇ (((X3 ◇ X2) ◇ (X4 ◇ (X4 ◇ (X3 ◇ X3)))) ◇ (X4 ◇ X4)))))) := superpose eq3563 eq7460 -- forward demodulation 7460,3563
  have eq7474 (X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ ((X2 ◇ X3) ◇ (sK1 ◇ ((X3 ◇ X2) ◇ ((X4 ◇ X4) ◇ ((X4 ◇ (X3 ◇ X3)) ◇ X4))))))) := superpose eq3633 eq7467 -- forward demodulation 7467,3633
  have eq7481 (X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ ((X2 ◇ X3) ◇ (sK1 ◇ ((X3 ◇ X2) ◇ (X4 ◇ (X4 ◇ (X3 ◇ X3)))))))) := superpose eq3273 eq7474 -- forward demodulation 7474,3273
  have eq7488 (X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ ((X2 ◇ X3) ◇ (sK1 ◇ ((X3 ◇ X2) ◇ (X4 ◇ X4)))))) := superpose eq2913 eq7481 -- forward demodulation 7481,2913
  have eq7495 (X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ ((X2 ◇ X3) ◇ (sK1 ◇ (X3 ◇ X2))))) := superpose eq2913 eq7488 -- forward demodulation 7488,2913
  have eq7502 (X2 X5 : G) : sK0 ≠ ((X2 ◇ X2) ◇ ((X5 ◇ X5) ◇ sK0)) := superpose eq4432 eq7495 -- forward demodulation 7495,4432
  have eq7509 (X5 : G) : sK0 ≠ (sK0 ◇ (X5 ◇ X5)) := superpose eq3273 eq7502 -- forward demodulation 7502,3273
  subsumption eq7509 eq2913

theorem Equation42323216_implies_Equation110520065 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation110520065 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation110520442 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation110520442 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation110520510_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation110520510 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X0)))) ◇ ((X0 ◇ X3) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq10 (X0 X1 : G) : (X0 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq14 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq10 eq10 -- superposition 10,10
  have eq19 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)) = X0 := superpose eq14 eq6 -- superposition 6,14
  have eq35 (X0 X1 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ (X0 ◇ X0)) = X0 := superpose eq14 eq19 -- superposition 19,14
  have eq39 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq19 eq10 -- superposition 10,19
  have eq42 (X0 X1 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) = X0 := superpose eq39 eq35 -- forward demodulation 35,39
  have eq49 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) ◇ X2)) ◇ X0) = X2 := superpose eq42 eq19 -- superposition 19,42
  have eq52 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq42 eq10 -- superposition 10,42
  have eq57 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X0) = X2 := superpose eq52 eq49 -- forward demodulation 49,52
  have eq69 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq52 eq42 -- superposition 42,52
  have eq72 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ (X0 ◇ X0)) = X0 := superpose eq52 eq19 -- superposition 19,52
  have eq73 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq52 eq42 -- superposition 42,52
  have eq89 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq52 eq73 -- forward demodulation 73,52
  have eq90 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq39 eq72 -- forward demodulation 72,39
  have eq127 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X2)) = X3 := superpose eq89 eq19 -- superposition 19,89
  have eq141 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq89 eq10 -- superposition 10,89
  have eq176 (X0 X1 X2 : G) : (X2 ◇ X2) = (((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0)) := superpose eq141 eq19 -- superposition 19,141
  have eq192 (X0 X1 X2 : G) : (X2 ◇ X2) = (((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) := superpose eq52 eq176 -- forward demodulation 176,52
  have eq282 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ X3))))) ◇ (X0 ◇ X2)) := superpose eq69 eq6 -- superposition 6,69
  have eq285 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ (X0 ◇ X2)) := superpose eq141 eq282 -- forward demodulation 282,141
  have eq289 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X0 ◇ X2)) := superpose eq69 eq285 -- forward demodulation 285,69
  have eq301 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((X0 ◇ X2) ◇ (X0 ◇ (X2 ◇ X0))) := superpose eq6 eq90 -- superposition 90,6
  have eq804 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X2) = (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X0)) := superpose eq19 eq57 -- superposition 57,19
  have eq810 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X2) ◇ X2) ◇ X0)) = X2 := superpose eq57 eq57 -- superposition 57,57
  have eq1205 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X2) = (X0 ◇ (X2 ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq90 eq804 -- superposition 804,90
  have eq1366 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = (X0 ◇ (X2 ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq192 eq1205 -- forward demodulation 1205,192
  have eq1932 (X0 X1 X2 X3 : G) : (X3 ◇ X2) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X3)) := superpose eq289 eq57 -- superposition 57,289
  have eq1991 (X1 X2 X3 : G) : (X3 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X3)) := superpose eq52 eq1932 -- forward demodulation 1932,52
  have eq2173 (X0 X1 X3 : G) : ((X0 ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)) = X0 := superpose eq1991 eq127 -- superposition 127,1991
  have eq2174 (X0 X1 : G) : ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X0 := superpose eq1991 eq19 -- superposition 19,1991
  have eq2192 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ ((X1 ◇ X0) ◇ X3)) ◇ (X0 ◇ X1)) = X3 := superpose eq1991 eq127 -- superposition 127,1991
  have eq2278 (X0 X1 X3 : G) : ((X3 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X3 := superpose eq1991 eq2192 -- forward demodulation 2192,1991
  have eq2328 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X0)))) = (X0 ◇ ((X4 ◇ X4) ◇ ((X0 ◇ X3) ◇ X2))) := superpose eq6 eq2173 -- superposition 2173,6
  have eq2375 (X0 X1 X2 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X1 := superpose eq90 eq2173 -- superposition 2173,90
  have eq2526 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X0)))) = (X0 ◇ (X2 ◇ (X0 ◇ X3))) := superpose eq1991 eq2328 -- forward demodulation 2328,1991
  have eq2549 (X0 X2 X3 : G) : (X0 ◇ (X2 ◇ (X0 ◇ X3))) = ((X0 ◇ (X3 ◇ X0)) ◇ X2) := superpose eq1991 eq2526 -- forward demodulation 2526,1991
  have eq3423 (X0 X1 X2 X3 : G) : (X0 ◇ ((X0 ◇ (X2 ◇ X3)) ◇ ((X3 ◇ X2) ◇ (X0 ◇ (X2 ◇ X3))))) = ((X1 ◇ X1) ◇ (X0 ◇ (X2 ◇ X3))) := superpose eq2278 eq301 -- superposition 301,2278
  have eq3424 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ (X4 ◇ X0)))) ◇ (((X0 ◇ X4) ◇ X3) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ (X4 ◇ X0))))))) = ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ (X4 ◇ X0))))) := superpose eq6 eq301 -- superposition 301,6
  have eq3683 (X0 X2 X3 X4 : G) : (X3 ◇ (X0 ◇ (X4 ◇ X0))) = (X0 ◇ (((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ (X4 ◇ X0)))) ◇ (((X0 ◇ X4) ◇ X3) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ (X4 ◇ X0))))))) := superpose eq90 eq3424 -- forward demodulation 3424,90
  have eq3684 (X0 X2 X3 : G) : ((X2 ◇ X3) ◇ X0) = (X0 ◇ ((X0 ◇ (X2 ◇ X3)) ◇ ((X3 ◇ X2) ◇ (X0 ◇ (X2 ◇ X3))))) := superpose eq1991 eq3423 -- forward demodulation 3423,1991
  have eq3744 (X0 X3 X4 : G) : (X3 ◇ (X0 ◇ (X4 ◇ X0))) = (X0 ◇ (((X0 ◇ (X4 ◇ X0)) ◇ X3) ◇ (((X0 ◇ X4) ◇ X3) ◇ ((X0 ◇ (X4 ◇ X0)) ◇ X3)))) := superpose eq1991 eq3683 -- forward demodulation 3683,1991
  have eq3763 (X0 X3 X4 : G) : (X3 ◇ (X0 ◇ (X4 ◇ X0))) = (X0 ◇ ((X0 ◇ (X3 ◇ (X0 ◇ X4))) ◇ (((X0 ◇ X4) ◇ X3) ◇ (X0 ◇ (X3 ◇ (X0 ◇ X4)))))) := superpose eq2549 eq3744 -- forward demodulation 3744,2549
  have eq3772 (X0 X3 X4 : G) : (X3 ◇ (X0 ◇ (X4 ◇ X0))) = ((X3 ◇ (X0 ◇ X4)) ◇ X0) := superpose eq3684 eq3763 -- forward demodulation 3763,3684
  have eq9309 (X0 X1 X2 X3 : G) : (X2 ◇ (X3 ◇ ((X1 ◇ ((X0 ◇ X0) ◇ X3)) ◇ X3))) = ((X2 ◇ ((X0 ◇ X0) ◇ X1)) ◇ X3) := superpose eq1366 eq3772 -- superposition 3772,1366
  have eq9320 (X0 X1 X2 X3 : G) : (X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)))) = ((X1 ◇ X0) ◇ ((X2 ◇ X2) ◇ X3)) := superpose eq810 eq3772 -- superposition 3772,810
  have eq9549 (X0 X1 X2 X3 : G) : ((X1 ◇ X0) ◇ ((X2 ◇ X2) ◇ X3)) = (X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq2173 eq9320 -- forward demodulation 9320,2173
  have eq9559 (X0 X1 X2 X3 : G) : ((X2 ◇ ((X0 ◇ X0) ◇ X1)) ◇ X3) = (X2 ◇ (X3 ◇ X1)) := superpose eq2375 eq9309 -- forward demodulation 9309,2375
  have eq11952 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq2174 eq9559 -- superposition 9559,2174
  have eq13123 : sK0 ≠ (sK1 ◇ (((sK1 ◇ sK1) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq11952 eq7 -- superposition 7,11952
  have eq13273 : sK0 ≠ ((sK1 ◇ sK1) ◇ ((sK1 ◇ sK1) ◇ sK0)) := superpose eq9549 eq13123 -- forward demodulation 13123,9549
  subsumption eq13273 eq90

theorem Equation42323216_implies_Equation110520510 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation110520510 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation110520844 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation110520844 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation110521225_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation110521225 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X4)))) ◇ ((X4 ◇ X3) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ (X5 ◇ X6)))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X4 ◇ (X6 ◇ X5)) ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 : G) : (X6 ◇ X5) = (((X1 ◇ X1) ◇ X0) ◇ ((X4 ◇ X3) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ (X0 ◇ (X5 ◇ X6)))))) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 : G) : (X0 ◇ ((X2 ◇ X1) ◇ (X2 ◇ X1))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq13 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X4) ◇ (X5 ◇ ((X4 ◇ (X0 ◇ (X3 ◇ X2))) ◇ (X6 ◇ X6))))) ◇ X0) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq15 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq11 eq11 -- superposition 11,11
  have eq186 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X0) ◇ (X2 ◇ X2)) = (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X0 ◇ X1)) := superpose eq10 eq10 -- superposition 10,10
  have eq215 (X0 X1 X2 X3 : G) : ((X1 ◇ X0) ◇ (X2 ◇ X2)) = ((X3 ◇ X3) ◇ (X0 ◇ X1)) := superpose eq15 eq186 -- forward demodulation 186,15
  have eq241 (X0 X1 X3 : G) : (X1 ◇ X0) = ((X3 ◇ X3) ◇ (X0 ◇ X1)) := superpose eq15 eq215 -- forward demodulation 215,15
  have eq275 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (X1 ◇ (X2 ◇ X3))) = ((X4 ◇ X4) ◇ (X1 ◇ (X0 ◇ (X3 ◇ X2)))) := superpose eq241 eq9 -- superposition 9,241
  have eq279 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ (X4 ◇ X5)))) = ((X0 ◇ X1) ◇ ((X3 ◇ (X5 ◇ X4)) ◇ X1)) := superpose eq241 eq9 -- superposition 9,241
  have eq291 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ (X6 ◇ X2)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X0)) ◇ X6)) = ((X3 ◇ X3) ◇ ((X0 ◇ X1) ◇ X2)) := superpose eq241 eq9 -- superposition 9,241
  have eq293 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq241 eq15 -- superposition 15,241
  have eq304 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ ((X1 ◇ X0) ◇ (X5 ◇ X5))))) = (((X6 ◇ X6) ◇ (X7 ◇ X4)) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ X7)) := superpose eq241 eq9 -- superposition 9,241
  have eq314 (X0 X1 X2 X3 X4 X5 X7 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ ((X1 ◇ X0) ◇ (X5 ◇ X5))))) = ((X4 ◇ X7) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ X7)) := superpose eq241 eq304 -- forward demodulation 304,241
  have eq319 (X0 X1 X2 X4 X5 X6 : G) : (X2 ◇ (X0 ◇ X1)) = (((X5 ◇ X5) ◇ (X6 ◇ X2)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X0)) ◇ X6)) := superpose eq241 eq291 -- forward demodulation 291,241
  have eq330 (X0 X1 X3 X4 X5 : G) : ((X0 ◇ X1) ◇ ((X3 ◇ (X5 ◇ X4)) ◇ X1)) = ((X0 ◇ (X4 ◇ X5)) ◇ X3) := superpose eq241 eq279 -- forward demodulation 279,241
  have eq334 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ (X2 ◇ X3))) = ((X0 ◇ (X3 ◇ X2)) ◇ X1) := superpose eq241 eq275 -- forward demodulation 275,241
  have eq347 (X0 X1 X3 X4 X5 X7 : G) : ((X4 ◇ X7) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ X7)) = ((X4 ◇ ((X1 ◇ X0) ◇ (X5 ◇ X5))) ◇ X3) := superpose eq241 eq314 -- forward demodulation 314,241
  have eq350 (X0 X1 X2 X5 X6 : G) : (X2 ◇ (X0 ◇ X1)) = (((X5 ◇ X5) ◇ (X6 ◇ X2)) ◇ ((X0 ◇ X1) ◇ X6)) := superpose eq241 eq319 -- forward demodulation 319,241
  have eq366 (X0 X1 X3 X4 X5 X7 : G) : ((X4 ◇ X7) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ X7)) = (X4 ◇ (X3 ◇ ((X5 ◇ X5) ◇ (X1 ◇ X0)))) := superpose eq334 eq347 -- forward demodulation 347,334
  have eq368 (X0 X1 X2 X5 X6 : G) : (X2 ◇ (X0 ◇ X1)) = ((X5 ◇ X5) ◇ (((X0 ◇ X1) ◇ X6) ◇ (X2 ◇ X6))) := superpose eq334 eq350 -- forward demodulation 350,334
  have eq372 (X0 X1 X3 X4 X7 : G) : ((X4 ◇ X7) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ X7)) = (X4 ◇ (X3 ◇ (X0 ◇ X1))) := superpose eq241 eq366 -- forward demodulation 366,241
  have eq373 (X0 X1 X2 X6 : G) : (X2 ◇ (X0 ◇ X1)) = ((X2 ◇ X6) ◇ ((X0 ◇ X1) ◇ X6)) := superpose eq241 eq368 -- forward demodulation 368,241
  have eq376 (X0 X1 X3 X4 X7 : G) : (X4 ◇ (X3 ◇ (X0 ◇ X1))) = ((X4 ◇ X7) ◇ (X3 ◇ (X7 ◇ (X1 ◇ X0)))) := superpose eq334 eq372 -- forward demodulation 372,334
  have eq452 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ ((X4 ◇ (X5 ◇ (X6 ◇ X7))) ◇ (X8 ◇ X8))) ◇ ((X7 ◇ X6) ◇ X4))))) = (((X9 ◇ X9) ◇ (X5 ◇ X3)) ◇ X0) := superpose eq13 eq9 -- superposition 9,13
  have eq457 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X0))) = (((X10 ◇ X10) ◇ (X11 ◇ X3)) ◇ ((X2 ◇ (X8 ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X6) ◇ X7) ◇ (X0 ◇ ((X7 ◇ (X8 ◇ (X6 ◇ X5))) ◇ (X9 ◇ X9))))))) ◇ X11)) := superpose eq13 eq9 -- superposition 9,13
  have eq487 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X0))) = ((X10 ◇ X10) ◇ (((X2 ◇ (X8 ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X6) ◇ X7) ◇ (X0 ◇ ((X7 ◇ (X8 ◇ (X6 ◇ X5))) ◇ (X9 ◇ X9))))))) ◇ X11) ◇ (X3 ◇ X11))) := superpose eq334 eq457 -- forward demodulation 457,334
  have eq492 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ ((X4 ◇ (X5 ◇ (X6 ◇ X7))) ◇ (X8 ◇ X8))) ◇ ((X7 ◇ X6) ◇ X4))))) = ((X9 ◇ X9) ◇ (X0 ◇ (X3 ◇ X5))) := superpose eq334 eq452 -- forward demodulation 452,334
  have eq575 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X11 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X0))) = ((X3 ◇ X11) ◇ ((X2 ◇ (X8 ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X6) ◇ X7) ◇ (X0 ◇ ((X7 ◇ (X8 ◇ (X6 ◇ X5))) ◇ (X9 ◇ X9))))))) ◇ X11)) := superpose eq241 eq487 -- forward demodulation 487,241
  have eq580 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ ((X4 ◇ (X5 ◇ (X6 ◇ X7))) ◇ (X8 ◇ X8))) ◇ ((X7 ◇ X6) ◇ X4))))) = ((X3 ◇ X5) ◇ X0) := superpose eq241 eq492 -- forward demodulation 492,241
  have eq663 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X0))) = ((X3 ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X6) ◇ X7) ◇ (X0 ◇ ((X7 ◇ (X8 ◇ (X6 ◇ X5))) ◇ (X9 ◇ X9))))) ◇ X8)) ◇ X2) := superpose eq330 eq575 -- forward demodulation 575,330
  have eq668 (X0 X2 X3 X4 X5 X6 X7 X8 : G) : ((X3 ◇ X5) ◇ X0) = ((X3 ◇ ((X0 ◇ ((X4 ◇ (X5 ◇ (X6 ◇ X7))) ◇ (X8 ◇ X8))) ◇ ((X7 ◇ X6) ◇ X4))) ◇ (X2 ◇ X2)) := superpose eq241 eq580 -- forward demodulation 580,241
  have eq749 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X0))) = (X3 ◇ (X2 ◇ (X8 ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X6) ◇ X7) ◇ (X0 ◇ ((X7 ◇ (X8 ◇ (X6 ◇ X5))) ◇ (X9 ◇ X9)))))))) := superpose eq334 eq663 -- forward demodulation 663,334
  have eq754 (X0 X2 X3 X4 X5 X6 X7 X8 : G) : ((X3 ◇ X5) ◇ X0) = (X3 ◇ ((X2 ◇ X2) ◇ (((X7 ◇ X6) ◇ X4) ◇ (X0 ◇ ((X4 ◇ (X5 ◇ (X6 ◇ X7))) ◇ (X8 ◇ X8)))))) := superpose eq334 eq668 -- forward demodulation 668,334
  have eq831 (X0 X1 X2 X3 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X0))) = (X3 ◇ (X2 ◇ (X8 ◇ ((X0 ◇ ((X7 ◇ (X8 ◇ (X6 ◇ X5))) ◇ (X9 ◇ X9))) ◇ ((X5 ◇ X6) ◇ X7))))) := superpose eq241 eq749 -- forward demodulation 749,241
  have eq835 (X0 X3 X4 X5 X6 X7 X8 : G) : (X3 ◇ ((X0 ◇ ((X4 ◇ (X5 ◇ (X6 ◇ X7))) ◇ (X8 ◇ X8))) ◇ ((X7 ◇ X6) ◇ X4))) = ((X3 ◇ X5) ◇ X0) := superpose eq241 eq754 -- forward demodulation 754,241
  have eq882 (X0 X1 X2 X3 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X0))) = (X3 ◇ (X2 ◇ (X8 ◇ (X0 ◇ (((X5 ◇ X6) ◇ X7) ◇ ((X9 ◇ X9) ◇ (X7 ◇ (X8 ◇ (X6 ◇ X5))))))))) := superpose eq334 eq831 -- forward demodulation 831,334
  have eq885 (X0 X3 X4 X5 X6 X7 X8 : G) : ((X3 ◇ X5) ◇ X0) = (X3 ◇ (X0 ◇ (((X7 ◇ X6) ◇ X4) ◇ ((X8 ◇ X8) ◇ (X4 ◇ (X5 ◇ (X6 ◇ X7))))))) := superpose eq334 eq835 -- forward demodulation 835,334
  have eq923 (X0 X1 X2 X3 X5 X6 X8 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X0))) = (X3 ◇ (X2 ◇ (X8 ◇ (X0 ◇ ((X5 ◇ X6) ◇ ((X9 ◇ X9) ◇ ((X6 ◇ X5) ◇ X8))))))) := superpose eq376 eq882 -- forward demodulation 882,376
  have eq925 (X0 X3 X5 X6 X7 X8 : G) : ((X3 ◇ X5) ◇ X0) = (X3 ◇ (X0 ◇ ((X7 ◇ X6) ◇ ((X8 ◇ X8) ◇ ((X6 ◇ X7) ◇ X5))))) := superpose eq376 eq885 -- forward demodulation 885,376
  have eq959 (X0 X1 X2 X3 X5 X6 X8 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X0))) = (X3 ◇ (X2 ◇ (X8 ◇ (X0 ◇ ((X5 ◇ X6) ◇ (X8 ◇ (X6 ◇ X5))))))) := superpose eq241 eq923 -- forward demodulation 923,241
  have eq961 (X0 X3 X5 X6 X7 : G) : ((X3 ◇ X5) ◇ X0) = (X3 ◇ (X0 ◇ ((X7 ◇ X6) ◇ (X5 ◇ (X6 ◇ X7))))) := superpose eq241 eq925 -- forward demodulation 925,241
  have eq990 (X0 X2 X3 X5 X6 X8 : G) : ((X3 ◇ X0) ◇ X2) = (X3 ◇ (X2 ◇ (X8 ◇ (X0 ◇ ((X5 ◇ X6) ◇ (X8 ◇ (X6 ◇ X5))))))) := superpose eq241 eq959 -- forward demodulation 959,241
  have eq1012 (X0 X2 X3 X8 : G) : ((X3 ◇ X0) ◇ X2) = (X3 ◇ (X2 ◇ ((X8 ◇ X8) ◇ X0))) := superpose eq961 eq990 -- forward demodulation 990,961
  have eq1148 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq293 eq7 -- superposition 7,293
  have eq1191 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq373 eq1148 -- forward demodulation 1148,373
  have eq1225 (X0 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq1012 eq1191 -- forward demodulation 1191,1012
  have eq1250 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq241 eq1225 -- forward demodulation 1225,241
  subsumption eq1250 eq15

theorem Equation42323216_implies_Equation110521225 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation110521225 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation113068011_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation113068011 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ X2) = (((((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1))) ◇ X0) ◇ (X4 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)))) ◇ ((X5 ◇ X5) ◇ X4)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ X0) ◇ ((X5 ◇ X5) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X0)) ◇ (X2 ◇ X4)))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 : G) : (X0 ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq13 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq10 eq10 -- superposition 10,10
  have eq15 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) = X1 := superpose eq10 eq6 -- superposition 6,10
  have eq16 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)) = X1 := superpose eq10 eq6 -- superposition 6,10
  have eq21 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X3)) ◇ X0) ◇ ((X4 ◇ X4) ◇ X0)) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq23 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X3)) ◇ X0) ◇ ((X4 ◇ X4) ◇ X0)) = X3 := superpose eq10 eq21 -- forward demodulation 21,10
  have eq25 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq10 eq15 -- forward demodulation 15,10
  have eq28 (X0 X1 X3 X4 : G) : ((((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X3)) ◇ X0) ◇ ((X4 ◇ X4) ◇ X0)) = X3 := superpose eq13 eq23 -- forward demodulation 23,13
  have eq30 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq13 eq25 -- forward demodulation 25,13
  have eq41 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ (X5 ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X3 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X1))) ◇ ((X0 ◇ X0) ◇ X3))))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X5)))) = X1 := superpose eq9 eq9 -- superposition 9,9
  have eq72 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ X4) ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X3 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X1))) ◇ ((X0 ◇ X0) ◇ X3))))) = X1 := superpose eq16 eq41 -- forward demodulation 41,16
  have eq89 (X0 X1 X2 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ X4) ◇ ((X2 ◇ X2) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X1)))) = X1 := superpose eq16 eq72 -- forward demodulation 72,16
  have eq99 (X0 X1 X2 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ X4) ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1)))) = X1 := superpose eq10 eq89 -- forward demodulation 89,10
  have eq103 (X0 X1 X2 X4 : G) : ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)))) = X1 := superpose eq13 eq99 -- forward demodulation 99,13
  have eq184 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((X2 ◇ X2) ◇ X1) := superpose eq8 eq8 -- superposition 8,8
  have eq383 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq184 eq7 -- superposition 7,184
  have eq390 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) = X2 := superpose eq184 eq6 -- superposition 6,184
  have eq404 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq184 eq30 -- superposition 30,184
  have eq520 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (sK0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (sK0 ◇ X0))) ◇ X1) ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (sK0 ◇ X0)))) ◇ ((X3 ◇ X3) ◇ X2)) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq8 eq383 -- superposition 383,8
  have eq571 (X0 X1 X2 : G) : ((X0 ◇ (X1 ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ X1)) = X0 := superpose eq16 eq6 -- superposition 6,16
  have eq587 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X0))) = (((((((((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X2) ◇ X4)) ◇ X0) ◇ (((((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X2) ◇ X4)) ◇ X0)) ◇ X4) ◇ (X5 ◇ (((((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X2) ◇ X4)) ◇ X0))) ◇ ((X6 ◇ X6) ◇ X5)) := superpose eq16 eq8 -- superposition 8,16
  have eq591 (X0 X2 X3 X4 X5 X6 : G) : (X2 ◇ X0) = (((((((((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X2) ◇ X4)) ◇ X0) ◇ (((((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X2) ◇ X4)) ◇ X0)) ◇ X4) ◇ (X5 ◇ (((((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X2) ◇ X4)) ◇ X0))) ◇ ((X6 ◇ X6) ◇ X5)) := superpose eq404 eq587 -- forward demodulation 587,404
  have eq594 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) = X0 := superpose eq13 eq571 -- forward demodulation 571,13
  have eq1010 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((((((X4 ◇ X4) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5)) ◇ X0) ◇ (((((X4 ◇ X4) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5)) ◇ X0)) ◇ X5) ◇ (X6 ◇ (((((X4 ◇ X4) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5)) ◇ X0))) ◇ ((X7 ◇ X7) ◇ X6)) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X3)) := superpose eq28 eq8 -- superposition 8,28
  have eq1017 (X0 X1 X3 X4 X5 X6 X7 : G) : (((((((((X4 ◇ X4) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5)) ◇ X0) ◇ (((((X4 ◇ X4) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5)) ◇ X0)) ◇ X5) ◇ (X6 ◇ (((((X4 ◇ X4) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5)) ◇ X0))) ◇ ((X7 ◇ X7) ◇ X6)) = ((X1 ◇ X1) ◇ (X0 ◇ X3)) := superpose eq30 eq1010 -- forward demodulation 1010,30
  have eq1075 (X0 X1 X3 : G) : (X3 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X3)) := superpose eq591 eq1017 -- forward demodulation 1017,591
  have eq1135 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ X0))) ◇ (X1 ◇ X1)) ◇ (X2 ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ X0)))) ◇ ((X3 ◇ X3) ◇ X2)) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq13 eq520 -- superposition 520,13
  have eq1233 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ (X2 ◇ (((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ X0)))) ◇ ((X3 ◇ X3) ◇ X2)) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq1075 eq1135 -- forward demodulation 1135,1075
  have eq1282 (X0 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ (sK0 ◇ X0)) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq390 eq1233 -- forward demodulation 1233,390
  have eq1394 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ X2) = (X0 ◇ ((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ (X6 ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ X0))))) ◇ (X2 ◇ X6)))) := superpose eq103 eq9 -- superposition 9,103
  have eq1452 (X0 X1 X2 X3 X4 X6 : G) : ((X1 ◇ X1) ◇ X2) = (X0 ◇ ((X2 ◇ X6) ◇ ((X6 ◇ X6) ◇ (X6 ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ X0))))))) := superpose eq1075 eq1394 -- forward demodulation 1394,1075
  have eq1512 (X0 X1 X2 X3 X4 X6 : G) : ((X1 ◇ X1) ◇ X2) = (X0 ◇ ((X2 ◇ X6) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ X0))) ◇ X6))) := superpose eq1075 eq1452 -- forward demodulation 1452,1075
  have eq1546 (X0 X1 X2 X6 : G) : ((X1 ◇ X1) ◇ X2) = (X0 ◇ ((X2 ◇ X6) ◇ ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ X0) ◇ X6))) := superpose eq404 eq1512 -- forward demodulation 1512,404
  have eq1558 (X0 X1 X2 X6 : G) : ((X1 ◇ X1) ◇ X2) = (X0 ◇ ((X2 ◇ X6) ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0) ◇ X6))) := superpose eq1075 eq1546 -- forward demodulation 1546,1075
  have eq1563 (X0 X1 X2 X6 : G) : ((X1 ◇ X1) ◇ X2) = (X0 ◇ ((X2 ◇ X6) ◇ (((X1 ◇ X1) ◇ X0) ◇ X6))) := superpose eq594 eq1558 -- forward demodulation 1558,594
  have eq1581 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ X1) ◇ (sK0 ◇ X1)) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq184 eq1282 -- superposition 1282,184
  have eq1582 (X0 X1 : G) : sK0 ≠ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (sK0 ◇ X1))) := superpose eq1563 eq1581 -- forward demodulation 1581,1563
  have eq1592 (X1 : G) : sK0 ≠ ((sK0 ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) := superpose eq1075 eq1582 -- forward demodulation 1582,1075
  subsumption eq1592 eq594

theorem Equation42323216_implies_Equation113068011 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation113068011 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation105881840_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation105881840
#print axioms HNAllLaws.Equation105882007_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation105882007
#print axioms HNAllLaws.Equation105882220_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation105882220
#print axioms HNAllLaws.Equation110519688_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation110519688
#print axioms HNAllLaws.Equation110520065_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation110520065
#print axioms HNAllLaws.Equation42323216_implies_Equation110520442
#print axioms HNAllLaws.Equation110520510_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation110520510
#print axioms HNAllLaws.Equation42323216_implies_Equation110520844
#print axioms HNAllLaws.Equation110521225_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation110521225
#print axioms HNAllLaws.Equation113068011_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation113068011
