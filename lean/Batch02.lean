import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation44390541_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation44390541 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) ◇ ((((X4 ◇ X4) ◇ X4) ◇ X0) ◇ ((X5 ◇ X5) ◇ X2))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ ((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ X3)))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ (((((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X5 ◇ X5) ◇ X3)) ◇ X1)) ◇ X0)) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq15 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X0)))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X2))) = X3 := superpose eq9 eq6 -- superposition 6,9
  have eq25 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ X1) ◇ ((X2 ◇ ((X3 ◇ X3) ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ X5)) ◇ X0) ◇ ((((X6 ◇ X6) ◇ X6) ◇ X1) ◇ ((X7 ◇ X7) ◇ X5))) = X6 := superpose eq9 eq8 -- superposition 8,9
  have eq32 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X5 ◇ X5) ◇ X3)))) ◇ ((X6 ◇ X6) ◇ X2)) ◇ ((((X7 ◇ X7) ◇ X7) ◇ X1) ◇ X0)) = X7 := superpose eq6 eq8 -- superposition 8,6
  have eq128 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((X0 ◇ ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X0))) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) = X2 := superpose eq9 eq10 -- superposition 10,9
  have eq141 (X0 X1 X2 X3 X4 : G) : (((((X0 ◇ X0) ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ ((((X4 ◇ X4) ◇ X4) ◇ X0) ◇ X1)) = X4 := superpose eq8 eq10 -- superposition 10,8
  have eq151 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (((((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X5 ◇ X5) ◇ X3)) ◇ ((X6 ◇ X6) ◇ X6)))) ◇ (X6 ◇ ((X7 ◇ X7) ◇ X0))) = X2 := superpose eq10 eq9 -- superposition 9,10
  have eq162 (X2 X3 X4 X5 : G) : ((((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X5 ◇ X5) ◇ X3)) = X2 := superpose eq15 eq151 -- forward demodulation 151,15
  have eq242 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ X0) ◇ X1) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X0) ◇ X1)) = X2 := superpose eq6 eq141 -- superposition 141,6
  have eq379 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((X1 ◇ X1) ◇ X0) := superpose eq162 eq6 -- superposition 6,162
  have eq398 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((X2 ◇ X2) ◇ X1) := superpose eq379 eq379 -- superposition 379,379
  have eq402 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ X2) = (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X2) := superpose eq141 eq379 -- superposition 379,141
  have eq776 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq398 eq7 -- superposition 7,398
  have eq877 (X0 X1 X2 X3 X4 X5 : G) : (X4 ◇ X4) = (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)))) ◇ (X1 ◇ ((X5 ◇ X5) ◇ X3))) := superpose eq398 eq15 -- superposition 15,398
  have eq887 (X0 X4 : G) : (X0 ◇ X0) = (X4 ◇ X4) := superpose eq15 eq877 -- forward demodulation 877,15
  have eq1619 (X0 X1 X2 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X2 ◇ X2)) := superpose eq887 eq398 -- superposition 398,887
  have eq2078 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq1619 eq6 -- superposition 6,1619
  have eq3215 (X0 X1 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq2078 eq9 -- superposition 9,2078
  have eq3315 (X0 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq402 eq3215 -- forward demodulation 3215,402
  have eq3641 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ (((((((X0 ◇ X0) ◇ X0) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1)) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X5 ◇ X5) ◇ X3)))) ◇ ((X6 ◇ X6) ◇ X2)) = X0 := superpose eq32 eq2078 -- superposition 2078,32
  have eq3644 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X0) ◇ ((X8 ◇ X8) ◇ ((((X2 ◇ X2) ◇ X2) ◇ (X3 ◇ (((((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ (X4 ◇ (X5 ◇ X5))) ◇ ((X6 ◇ X6) ◇ X4)))) ◇ ((X7 ◇ X7) ◇ X3)))) = X1 := superpose eq32 eq162 -- superposition 162,32
  have eq3819 (X0 X1 X2 X3 X4 X6 X7 X8 : G) : ((((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X0) ◇ ((X8 ◇ X8) ◇ ((((X2 ◇ X2) ◇ X2) ◇ (X3 ◇ (((((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X4) ◇ ((X6 ◇ X6) ◇ X4)))) ◇ ((X7 ◇ X7) ◇ X3)))) = X1 := superpose eq2078 eq3644 -- forward demodulation 3644,2078
  have eq3822 (X0 X1 X2 X3 X5 X6 : G) : ((((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ (((((((X0 ◇ X0) ◇ X0) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1)) ◇ X3) ◇ ((X5 ◇ X5) ◇ X3)))) ◇ ((X6 ◇ X6) ◇ X2)) = X0 := superpose eq2078 eq3641 -- forward demodulation 3641,2078
  have eq4038 (X0 X1 X2 X3 X4 X6 X7 X8 : G) : ((X1 ◇ X0) ◇ ((X8 ◇ X8) ◇ ((((X2 ◇ X2) ◇ X2) ◇ (X3 ◇ (((((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X4) ◇ ((X6 ◇ X6) ◇ X4)))) ◇ ((X7 ◇ X7) ◇ X3)))) = X1 := superpose eq3315 eq3819 -- forward demodulation 3819,3315
  have eq4169 (X0 X1 X8 : G) : ((X1 ◇ X0) ◇ ((X8 ◇ X8) ◇ X0)) = X1 := superpose eq3822 eq4038 -- forward demodulation 4038,3822
  have eq4371 (X0 X1 X2 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X1 := superpose eq4169 eq4169 -- superposition 4169,4169
  have eq4439 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq4169 eq398 -- superposition 398,4169
  have eq4766 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X2)) = (X2 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq4371 eq6 -- superposition 6,4371
  have eq4814 (X0 X1 X2 : G) : (X2 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X2)) := superpose eq4439 eq4766 -- forward demodulation 4766,4439
  have eq5604 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X0) = (X2 ◇ (((X0 ◇ X1) ◇ ((X3 ◇ ((X4 ◇ X4) ◇ ((X3 ◇ X3) ◇ X3))) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)))) := superpose eq4814 eq128 -- superposition 128,4814
  have eq5624 (X0 X1 X2 : G) : ((X2 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X2 := superpose eq4814 eq4371 -- superposition 4371,4814
  have eq5719 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X0) = (X2 ◇ ((X0 ◇ X1) ◇ ((X3 ◇ ((X4 ◇ X4) ◇ ((X3 ◇ X3) ◇ X3))) ◇ X2))) := superpose eq2078 eq5604 -- forward demodulation 5604,2078
  have eq5799 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (X2 ◇ ((X0 ◇ X1) ◇ ((X3 ◇ X3) ◇ X2))) := superpose eq4439 eq5719 -- forward demodulation 5719,4439
  have eq6031 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X1) ◇ X2) = (X0 ◇ (X2 ◇ (((X0 ◇ X0) ◇ X0) ◇ X1))) := superpose eq242 eq5624 -- superposition 5624,242
  have eq6043 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X3)))) = (X0 ◇ (((X4 ◇ X4) ◇ X2) ◇ X3)) := superpose eq15 eq5624 -- superposition 5624,15
  have eq6208 (X0 X2 X3 X4 : G) : (X0 ◇ (((X4 ◇ X4) ◇ X2) ◇ X3)) = ((X0 ◇ ((X3 ◇ X3) ◇ X3)) ◇ ((X2 ◇ X2) ◇ X2)) := superpose eq4814 eq6043 -- forward demodulation 6043,4814
  have eq6479 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X3 ◇ X3) ◇ X4)))))) ◇ X4) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq25 eq776 -- superposition 776,25
  have eq6483 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (((sK2 ◇ sK2) ◇ sK2) ◇ ((((X0 ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X3 ◇ X3) ◇ X4)))))) ◇ X4) ◇ sK0) ◇ sK2)) := superpose eq6031 eq6479 -- forward demodulation 6479,6031
  have eq6497 (X0 X2 X3 X4 : G) : sK0 ≠ (((sK2 ◇ sK2) ◇ sK2) ◇ ((((X0 ◇ (((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X3 ◇ X3) ◇ X4))) ◇ ((X0 ◇ X0) ◇ X0))) ◇ X4) ◇ sK0) ◇ sK2)) := superpose eq4814 eq6483 -- forward demodulation 6483,4814
  have eq6508 (X2 X3 X4 : G) : sK0 ≠ (((sK2 ◇ sK2) ◇ sK2) ◇ ((((((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X3 ◇ X3) ◇ X4)) ◇ (X2 ◇ X2)) ◇ X4) ◇ sK0) ◇ sK2)) := superpose eq5799 eq6497 -- forward demodulation 6497,5799
  have eq6516 (X3 X4 : G) : sK0 ≠ (((sK2 ◇ sK2) ◇ sK2) ◇ (((((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4) ◇ sK0) ◇ sK2)) := superpose eq2078 eq6508 -- forward demodulation 6508,2078
  have eq6523 (X3 X4 : G) : sK0 ≠ (((sK2 ◇ sK2) ◇ sK2) ◇ (((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ sK0) ◇ sK2)) := superpose eq4371 eq6516 -- forward demodulation 6516,4371
  have eq6525 : sK0 ≠ ((((sK2 ◇ sK2) ◇ sK2) ◇ ((sK2 ◇ sK2) ◇ sK2)) ◇ ((sK0 ◇ sK0) ◇ sK0)) := superpose eq6208 eq6523 -- forward demodulation 6523,6208
  subsumption eq6525 eq4439

theorem Equation42323216_implies_Equation44390541 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation44390541 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation44410811_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation44410811 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X2 ◇ (X1 ◇ X1))) ◇ ((X3 ◇ X3) ◇ X2)) = (X1 ◇ ((X0 ◇ (X4 ◇ X1)) ◇ ((X5 ◇ X5) ◇ X4))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ ((X4 ◇ X4) ◇ (((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3)) ◇ X0) ◇ (X2 ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3)))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (X4 ◇ (X3 ◇ X3))) ◇ ((X5 ◇ X5) ◇ X4)) ◇ X1)) ◇ X0)) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq15 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X0 ◇ X0) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X5 ◇ (X0 ◇ X0))) ◇ ((X6 ◇ X6) ◇ X5))) = ((X0 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X1))) ◇ ((X4 ◇ X4) ◇ (X3 ◇ X3))) := superpose eq8 eq8 -- superposition 8,8
  have eq33 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2)))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq40 (X0 X1 X2 X3 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ (X0 ◇ X0))) ◇ ((X3 ◇ X3) ◇ X2)) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq44 (X0 X3 X4 X5 X6 : G) : ((X0 ◇ X0) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X5 ◇ (X0 ◇ X0))) ◇ ((X6 ◇ X6) ◇ X5))) = ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ (X3 ◇ X3))) := superpose eq6 eq15 -- forward demodulation 15,6
  have eq45 (X0 X3 X4 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ (X3 ◇ X3))) := superpose eq6 eq44 -- forward demodulation 44,6
  have eq94 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq45 eq45 -- superposition 45,45
  have eq114 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X3 ◇ X3) ◇ X2)) := superpose eq45 eq8 -- superposition 8,45
  have eq132 (X0 X2 X3 : G) : (X0 ◇ X0) = (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X3 ◇ X3) ◇ X2)) := superpose eq45 eq114 -- forward demodulation 114,45
  have eq141 (X0 X2 X3 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X0))) ◇ ((X3 ◇ X3) ◇ X2)) := superpose eq94 eq132 -- forward demodulation 132,94
  have eq148 (X0 X2 X3 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X2 ◇ (X0 ◇ X0))) ◇ ((X3 ◇ X3) ◇ X2)) := superpose eq94 eq141 -- forward demodulation 141,94
  have eq274 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X0))) ◇ ((X3 ◇ X3) ◇ X2)) = (X0 ◇ (((X1 ◇ X1) ◇ (X4 ◇ X0)) ◇ ((X5 ◇ X5) ◇ X4))) := superpose eq94 eq8 -- superposition 8,94
  have eq325 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X0) ◇ (X2 ◇ (X0 ◇ X0))) ◇ ((X3 ◇ X3) ◇ X2)) = (X0 ◇ (((X1 ◇ X1) ◇ (X4 ◇ X0)) ◇ ((X5 ◇ X5) ◇ X4))) := superpose eq94 eq274 -- forward demodulation 274,94
  have eq336 (X0 X1 X4 X5 : G) : (X0 ◇ X0) = (X0 ◇ (((X1 ◇ X1) ◇ (X4 ◇ X0)) ◇ ((X5 ◇ X5) ◇ X4))) := superpose eq148 eq325 -- forward demodulation 325,148
  have eq363 (X0 X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ ((((X0 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X1))) ◇ (X0 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X1)))) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X1)))))))) := superpose eq8 eq10 -- superposition 10,8
  have eq374 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))))) ◇ X2) ◇ (X0 ◇ X0))))) := superpose eq94 eq10 -- superposition 10,94
  have eq415 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X2 ◇ ((X3 ◇ X3) ◇ ((((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0)))) ◇ X2) ◇ (X0 ◇ X0))))) := superpose eq45 eq374 -- forward demodulation 374,45
  have eq425 (X0 X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ ((((X0 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X1))) ◇ (X0 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X1)))) ◇ X3) ◇ (X0 ◇ X0))))) := superpose eq33 eq363 -- forward demodulation 363,33
  have eq454 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) ◇ X2) ◇ (X0 ◇ X0))))) := superpose eq94 eq415 -- forward demodulation 415,94
  have eq461 (X0 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3) ◇ (X0 ◇ X0))))) := superpose eq336 eq425 -- forward demodulation 425,336
  have eq478 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (X0 ◇ X0))))) := superpose eq94 eq454 -- forward demodulation 454,94
  have eq482 (X0 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X0 ◇ X0))))) := superpose eq94 eq461 -- forward demodulation 461,94
  have eq488 (X0 X1 X2 X3 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))))) := superpose eq94 eq478 -- forward demodulation 478,94
  have eq490 (X0 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (X3 ◇ ((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X0 ◇ X0))))) := superpose eq94 eq482 -- forward demodulation 482,94
  have eq494 (X0 X5 : G) : (X0 ◇ X0) = ((X5 ◇ X5) ◇ (X0 ◇ X0)) := superpose eq488 eq490 -- forward demodulation 490,488
  have eq508 (X0 : G) : (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq494 eq6 -- superposition 6,494
  have eq526 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq494 eq94 -- superposition 94,494
  have eq590 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq94 eq508 -- forward demodulation 508,94
  have eq1189 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq526 eq7 -- superposition 7,526
  have eq1214 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq526 eq590 -- superposition 590,526
  have eq1341 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X0)) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X0)))) = ((X0 ◇ (X3 ◇ (X1 ◇ X1))) ◇ ((X4 ◇ X4) ◇ X3)) := superpose eq10 eq40 -- superposition 40,10
  have eq1357 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X1 ◇ X1))) = X2 := superpose eq526 eq40 -- superposition 40,526
  have eq1379 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (X4 ◇ (X3 ◇ X3))) ◇ ((X5 ◇ X5) ◇ X4)) ◇ (X1 ◇ X1))) ◇ X0) = X2 := superpose eq6 eq40 -- superposition 40,6
  have eq1383 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ ((((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X5) ◇ (X6 ◇ (X4 ◇ X4))) ◇ ((X7 ◇ X7) ◇ X6)) ◇ (X3 ◇ X3))) ◇ X5) ◇ (X1 ◇ X1))) ◇ X0) = X2 := superpose eq11 eq40 -- superposition 40,11
  have eq1409 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ X0)) ◇ (X1 ◇ (X2 ◇ X2))) = ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ ((X4 ◇ X4) ◇ (X3 ◇ X3))))) := superpose eq40 eq33 -- superposition 33,40
  have eq1424 (X0 X1 X2 X4 : G) : ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ X0)) ◇ (X1 ◇ (X2 ◇ X2))) = ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ (X4 ◇ X4)))) := superpose eq1214 eq1409 -- forward demodulation 1409,1214
  have eq1440 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ ((((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X5) ◇ (X6 ◇ (X4 ◇ X4))) ◇ ((X7 ◇ X7) ◇ X6)) ◇ (X3 ◇ X3))) ◇ X5)) ◇ X0) = X2 := superpose eq1214 eq1383 -- forward demodulation 1383,1214
  have eq1444 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (X4 ◇ (X3 ◇ X3))) ◇ ((X5 ◇ X5) ◇ X4))) ◇ X0) = X2 := superpose eq1214 eq1379 -- forward demodulation 1379,1214
  have eq1459 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X0 ◇ X0)) ◇ (X3 ◇ X3)) = X2 := superpose eq1214 eq1357 -- forward demodulation 1357,1214
  have eq1468 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X0)) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X0)))) = ((X0 ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) := superpose eq1214 eq1341 -- forward demodulation 1341,1214
  have eq1492 (X0 X1 X2 : G) : ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ X0)) ◇ (X1 ◇ (X2 ◇ X2))) = ((X1 ◇ X1) ◇ (X1 ◇ X0)) := superpose eq1214 eq1424 -- forward demodulation 1424,1214
  have eq1507 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X5) ◇ (X6 ◇ (X4 ◇ X4))) ◇ ((X7 ◇ X7) ◇ X6))) ◇ X5)) ◇ X0) = X2 := superpose eq1214 eq1440 -- forward demodulation 1440,1214
  have eq1511 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4))) ◇ X0) = X2 := superpose eq1214 eq1444 -- forward demodulation 1444,1214
  have eq1524 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X0 ◇ X0)) = X2 := superpose eq1214 eq1459 -- forward demodulation 1459,1214
  have eq1532 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) = ((X2 ◇ X2) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)))) := superpose eq1214 eq1468 -- forward demodulation 1468,1214
  have eq1543 (X0 X1 X2 : G) : ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X1) = ((X1 ◇ X1) ◇ (X1 ◇ X0)) := superpose eq1214 eq1492 -- forward demodulation 1492,1214
  have eq1552 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ (((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X5) ◇ X6) ◇ ((X7 ◇ X7) ◇ X6))) ◇ X5)) ◇ X0) = X2 := superpose eq1214 eq1507 -- forward demodulation 1507,1214
  have eq1556 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X3 ◇ X3) ◇ X0) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4))) ◇ X0) = X2 := superpose eq1214 eq1511 -- forward demodulation 1511,1214
  have eq1564 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq1214 eq1524 -- forward demodulation 1524,1214
  have eq1572 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) = ((X2 ◇ X2) ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0)))) := superpose eq1214 eq1532 -- forward demodulation 1532,1214
  have eq1583 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X0)) = (((X2 ◇ X2) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X1) := superpose eq1214 eq1543 -- forward demodulation 1543,1214
  have eq1591 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ ((((X4 ◇ X4) ◇ X5) ◇ X6) ◇ ((X7 ◇ X7) ◇ X6))) ◇ X5)) ◇ X0) = X2 := superpose eq1214 eq1552 -- forward demodulation 1552,1214
  have eq1595 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X3 ◇ X3) ◇ X0) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4))) ◇ X0) = X2 := superpose eq1214 eq1556 -- forward demodulation 1556,1214
  have eq1606 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) = ((X2 ◇ X2) ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X1 ◇ X1)) ◇ X0)) := superpose eq1564 eq1572 -- forward demodulation 1572,1564
  have eq1613 (X0 X1 : G) : (X0 ◇ X1) = ((X1 ◇ X1) ◇ (X1 ◇ X0)) := superpose eq1564 eq1583 -- forward demodulation 1583,1564
  have eq1619 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X3 ◇ X3) ◇ X0) ◇ ((((X4 ◇ X4) ◇ X5) ◇ X6) ◇ ((X7 ◇ X7) ◇ X6))) ◇ X5)) ◇ X0) = X2 := superpose eq1214 eq1591 -- forward demodulation 1591,1214
  have eq1623 (X0 X2 X3 X4 X5 : G) : ((X2 ◇ ((((X3 ◇ X3) ◇ X0) ◇ X4) ◇ ((X5 ◇ X5) ◇ X4))) ◇ X0) = X2 := superpose eq1564 eq1595 -- forward demodulation 1595,1564
  have eq1628 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) = ((X2 ◇ X2) ◇ ((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0)) := superpose eq1214 eq1606 -- forward demodulation 1606,1214
  have eq1632 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X2 ◇ (X1 ◇ X1)) ◇ ((((X3 ◇ X3) ◇ X0) ◇ ((((X4 ◇ X4) ◇ X5) ◇ X6) ◇ ((X7 ◇ X7) ◇ X6))) ◇ X5)) ◇ X0) = X2 := superpose eq1613 eq1619 -- forward demodulation 1619,1613
  have eq1635 (X0 X3 X4 : G) : ((X0 ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) = X0 := superpose eq1564 eq1628 -- forward demodulation 1628,1564
  have eq1638 (X0 X1 X2 X3 : G) : (((X2 ◇ (X1 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X0) = X2 := superpose eq1623 eq1632 -- forward demodulation 1632,1623
  have eq1641 (X0 X2 X3 : G) : ((X2 ◇ ((X3 ◇ X3) ◇ X0)) ◇ X0) = X2 := superpose eq1214 eq1638 -- forward demodulation 1638,1214
  have eq2688 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X1)) := superpose eq526 eq1613 -- superposition 1613,526
  have eq2693 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = ((X0 ◇ X0) ◇ X0) := superpose eq1214 eq1613 -- superposition 1613,1214
  have eq2704 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ (X2 ◇ (X3 ◇ X3)))) = ((((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ (X2 ◇ (X3 ◇ X3))) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ (X2 ◇ (X3 ◇ X3)))) ◇ X0) := superpose eq40 eq1613 -- superposition 1613,40
  have eq2806 (X0 X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) ◇ X2) ◇ (X3 ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0)))) ◇ ((X4 ◇ X4) ◇ X3)) = ((X1 ◇ X0) ◇ ((X2 ◇ (X0 ◇ X1)) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X1)))) := superpose eq1613 eq8 -- superposition 8,1613
  have eq2817 (X0 X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) ◇ X2) ◇ (X3 ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0)))) ◇ ((X4 ◇ X4) ◇ X3)) = ((X1 ◇ X0) ◇ ((X2 ◇ (X0 ◇ X1)) ◇ (X5 ◇ X5))) := superpose eq1214 eq2806 -- forward demodulation 2806,1214
  have eq2858 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X2)) = ((((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X2) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X2)) ◇ X0) := superpose eq1214 eq2704 -- forward demodulation 2704,1214
  have eq2876 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) ◇ X2) ◇ (X3 ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0)))) ◇ ((X4 ◇ X4) ◇ X3)) = ((X1 ◇ X0) ◇ (X2 ◇ (X0 ◇ X1))) := superpose eq1214 eq2817 -- forward demodulation 2817,1214
  have eq2904 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X2)) := superpose eq2693 eq2858 -- forward demodulation 2858,2693
  have eq2914 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X0) ◇ (X2 ◇ (X0 ◇ X1))) = ((((((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) := superpose eq1214 eq2876 -- forward demodulation 2876,1214
  have eq2927 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ X2)) := superpose eq1613 eq2904 -- forward demodulation 2904,1613
  have eq2930 (X0 X1 X2 : G) : ((((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) ◇ X2) = ((X1 ◇ X0) ◇ (X2 ◇ (X0 ◇ X1))) := superpose eq1635 eq2914 -- forward demodulation 2914,1635
  have eq2937 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2)) := superpose eq1214 eq2927 -- forward demodulation 2927,1214
  have eq2938 (X0 X1 X2 : G) : (((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ X2) = ((X1 ◇ X0) ◇ (X2 ◇ (X0 ◇ X1))) := superpose eq1214 eq2930 -- forward demodulation 2930,1214
  have eq6412 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1641 eq1189 -- superposition 1189,1641
  have eq6414 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (X3 ◇ (X1 ◇ X1))) ◇ ((X4 ◇ X4) ◇ X3)) = (X1 ◇ ((X2 ◇ X0) ◇ ((X6 ◇ X6) ◇ (X0 ◇ ((X5 ◇ X5) ◇ X1))))) := superpose eq1641 eq8 -- superposition 8,1641
  have eq6449 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (X3 ◇ (X1 ◇ X1))) ◇ ((X4 ◇ X4) ◇ X3)) = (X1 ◇ ((X2 ◇ X0) ◇ (((X5 ◇ X5) ◇ X1) ◇ X0))) := superpose eq2688 eq6414 -- forward demodulation 6414,2688
  have eq6451 (X0 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ sK1) ◇ (sK0 ◇ (sK1 ◇ (X0 ◇ X0)))) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq2938 eq6412 -- forward demodulation 6412,2938
  have eq6530 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) = (X1 ◇ ((X2 ◇ X0) ◇ (((X5 ◇ X5) ◇ X1) ◇ X0))) := superpose eq1214 eq6449 -- forward demodulation 6449,1214
  have eq6531 (X0 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ sK1) ◇ (sK0 ◇ sK1)) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1214 eq6451 -- forward demodulation 6451,1214
  have eq6576 (X0 X1 X2 X5 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) = (X1 ◇ ((X2 ◇ X0) ◇ (((X5 ◇ X5) ◇ X1) ◇ X0))) := superpose eq1635 eq6530 -- forward demodulation 6530,1635
  have eq6577 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq2937 eq6531 -- forward demodulation 6531,2937
  have eq6604 (X0 X1 X2 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X1 ◇ X1))) = (X1 ◇ ((X2 ◇ X0) ◇ (((X5 ◇ X5) ◇ X1) ◇ X0))) := superpose eq2938 eq6576 -- forward demodulation 6576,2938
  have eq6621 (X0 X1 X2 X5 : G) : ((X1 ◇ X1) ◇ X2) = (X1 ◇ ((X2 ◇ X0) ◇ (((X5 ◇ X5) ◇ X1) ◇ X0))) := superpose eq2688 eq6604 -- forward demodulation 6604,2688
  have eq8935 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq526 eq6577 -- superposition 6577,526
  have eq8948 (X0 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq6621 eq8935 -- forward demodulation 8935,6621
  subsumption eq8948 eq1564

theorem Equation42323216_implies_Equation44410811 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation44410811 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation44445959_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation44445959 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ X0) ◇ (X3 ◇ (X2 ◇ X2))) ◇ ((X4 ◇ X4) ◇ X3)) = (X1 ◇ ((X0 ◇ (X2 ◇ X1)) ◇ ((X5 ◇ X5) ◇ X2))) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) ◇ ((((X2 ◇ X2) ◇ X4) ◇ X0) ◇ ((X5 ◇ X5) ◇ X2))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((((((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X4) ◇ X2)) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X4) ◇ X2))) ◇ X5) ◇ (((((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X4) ◇ X2)) ◇ X1)) ◇ X0)) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq14 (X0 X1 X2 X3 X4 X5 X6 : G) : (X5 ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X5)) ◇ ((X6 ◇ X6) ◇ X1))) = ((X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2))) ◇ ((X4 ◇ X4) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) := superpose eq8 eq8 -- superposition 8,8
  have eq17 (X0 X1 X2 X3 X6 X7 : G) : (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2))) = (X6 ◇ ((X1 ◇ (X2 ◇ X6)) ◇ ((X7 ◇ X7) ◇ X2))) := superpose eq8 eq8 -- superposition 8,8
  have eq19 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X4) ◇ X1)) = (((((X5 ◇ X5) ◇ X0) ◇ (X5 ◇ X3)) ◇ ((X6 ◇ X6) ◇ X5)) ◇ ((X2 ◇ X0) ◇ ((X7 ◇ X7) ◇ X3))) := superpose eq6 eq8 -- superposition 8,6
  have eq30 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ (X2 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X0)) = ((((X4 ◇ X4) ◇ X1) ◇ (X4 ◇ (X2 ◇ X2))) ◇ ((X5 ◇ X5) ◇ X4)) := superpose eq8 eq8 -- superposition 8,8
  have eq32 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2)))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq33 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (X2 ◇ X2)) = (X1 ◇ ((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2))) ◇ ((X4 ◇ X4) ◇ (X1 ◇ X1)))) := superpose eq8 eq6 -- superposition 6,8
  have eq38 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X0 ◇ (X1 ◇ X1))) ◇ ((X3 ◇ X3) ◇ X0)) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq41 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X2) = ((X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2))) ◇ ((X4 ◇ X4) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) := superpose eq6 eq14 -- forward demodulation 14,6
  have eq53 (X0 X1 X2 X3 X6 X7 : G) : ((X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2))) ◇ (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X6) ◇ X1) ◇ ((X7 ◇ X7) ◇ (X2 ◇ X2)))) = X6 := superpose eq8 eq9 -- superposition 9,8
  have eq64 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X4 ◇ X4) ◇ (X5 ◇ (X2 ◇ X2))) ◇ (X4 ◇ X5)) ◇ ((X6 ◇ X6) ◇ X4)) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2)))) = X1 := superpose eq8 eq9 -- superposition 9,8
  have eq176 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq38 eq38 -- superposition 38,38
  have eq373 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X1))) ◇ ((X2 ◇ X2) ◇ X0)) := superpose eq176 eq38 -- superposition 38,176
  have eq392 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq176 eq32 -- superposition 32,176
  have eq526 (X0 X1 X2 X3 X4 : G) : (X3 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X3)) ◇ ((X4 ◇ X4) ◇ X1))) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) := superpose eq392 eq8 -- superposition 8,392
  have eq546 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (X0 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X0)))) := superpose eq392 eq32 -- superposition 32,392
  have eq556 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq32 eq546 -- forward demodulation 546,32
  have eq560 (X0 X1 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = (X3 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X3)) ◇ ((X4 ◇ X4) ◇ X1))) := superpose eq373 eq526 -- forward demodulation 526,373
  have eq566 (X0 X1 X3 X4 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (X3 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X3)) ◇ ((X4 ◇ X4) ◇ X1))) := superpose eq556 eq560 -- forward demodulation 560,556
  have eq571 (X0 X1 X3 X4 : G) : (X0 ◇ X0) = (X3 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X3)) ◇ ((X4 ◇ X4) ◇ X1))) := superpose eq556 eq566 -- forward demodulation 566,556
  have eq623 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X2 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X1)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))) := superpose eq392 eq30 -- superposition 30,392
  have eq696 (X0 X1 X2 X3 X5 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X2 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X0))) ◇ ((X5 ◇ X5) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) := superpose eq30 eq33 -- superposition 33,30
  have eq740 (X0 X1 X2 X3 X5 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X2 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X0))) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X1)))) := superpose eq556 eq696 -- forward demodulation 696,556
  have eq770 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X2 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X1)) := superpose eq373 eq623 -- forward demodulation 623,373
  have eq795 (X1 X5 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X1)))) := superpose eq6 eq740 -- forward demodulation 740,6
  have eq806 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X2 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X1)) := superpose eq556 eq770 -- forward demodulation 770,556
  have eq822 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X2 ◇ X2))) ◇ ((X3 ◇ X3) ◇ X1)) := superpose eq556 eq806 -- forward demodulation 806,556
  have eq872 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0)))) = X2 := superpose eq556 eq6 -- superposition 6,556
  have eq895 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X1)) = ((X0 ◇ X0) ◇ ((X2 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1))) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0)))) := superpose eq556 eq33 -- superposition 33,556
  have eq910 (X0 X1 X4 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X1)) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0)))) := superpose eq571 eq895 -- forward demodulation 895,571
  have eq921 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq795 eq910 -- forward demodulation 910,795
  have eq998 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ X0) = (X4 ◇ ((((X2 ◇ X2) ◇ (X1 ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X0)))) ◇ ((X2 ◇ X2) ◇ X4)) ◇ ((X5 ◇ X5) ◇ (X2 ◇ X2)))) := superpose eq41 eq17 -- superposition 17,41
  have eq1035 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (X1 ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq872 eq998 -- forward demodulation 998,872
  have eq1113 (X0 X2 : G) : (X0 ◇ X0) = ((X2 ◇ X2) ◇ (X2 ◇ X2)) := superpose eq571 eq1035 -- forward demodulation 1035,571
  have eq1189 (X0 X2 : G) : (X2 ◇ X2) = (X0 ◇ X0) := superpose eq921 eq1113 -- forward demodulation 1113,921
  have eq1428 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1189 eq7 -- superposition 7,1189
  have eq1429 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X3) ◇ (X2 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X2))) = X3 := superpose eq1189 eq6 -- superposition 6,1189
  have eq1449 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (X2 ◇ ((X3 ◇ (X1 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X1)))) = X3 := superpose eq1189 eq32 -- superposition 32,1189
  have eq1578 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0)))) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X4) ◇ X2) ◇ ((X5 ◇ X5) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) = X4 := superpose eq176 eq53 -- superposition 53,176
  have eq1597 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X3) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ X4) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) = X3 := superpose eq176 eq53 -- superposition 53,176
  have eq1674 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ (X2 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X2))) ◇ ((X0 ◇ X0) ◇ ((X5 ◇ X5) ◇ (X2 ◇ X2)))) = X3 := superpose eq1189 eq53 -- superposition 53,1189
  have eq1713 (X0 X1 : G) : ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = X0 := superpose eq53 eq32 -- superposition 32,53
  have eq1717 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)))) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ X3)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X4 ◇ X4) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))))) = X3 := superpose eq53 eq38 -- superposition 38,53
  have eq1745 (X0 X1 X2 X3 : G) : (((((X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)))) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ X3)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) = X3 := superpose eq1449 eq1717 -- forward demodulation 1717,1449
  have eq1749 (X0 X1 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq921 eq1713 -- forward demodulation 1713,921
  have eq1779 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ (X2 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X2))) ◇ ((X0 ◇ X0) ◇ (X5 ◇ X5))) = X3 := superpose eq921 eq1674 -- forward demodulation 1674,921
  have eq1842 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X3) ◇ (X0 ◇ X0)) ◇ (X4 ◇ X4))) = X3 := superpose eq921 eq1597 -- forward demodulation 1597,921
  have eq1861 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0)))) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X4) ◇ X2) ◇ (X5 ◇ X5))) = X4 := superpose eq921 eq1578 -- forward demodulation 1578,921
  have eq1885 (X0 X1 X2 X3 : G) : (((((X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ X3)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X3 := superpose eq921 eq1745 -- forward demodulation 1745,921
  have eq1889 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq392 eq1749 -- forward demodulation 1749,392
  have eq1914 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ (X2 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X2))) ◇ (X0 ◇ X0)) = X3 := superpose eq921 eq1779 -- forward demodulation 1779,921
  have eq1970 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X3) ◇ (X0 ◇ X0)) ◇ (X4 ◇ X4))) = X3 := superpose eq921 eq1842 -- forward demodulation 1842,921
  have eq1989 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0)))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4) ◇ X2) ◇ (X5 ◇ X5))) = X4 := superpose eq921 eq1861 -- forward demodulation 1861,921
  have eq2010 (X0 X1 X2 X3 : G) : (((((X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X3)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X3 := superpose eq392 eq1885 -- forward demodulation 1885,392
  have eq2014 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq921 eq1889 -- forward demodulation 1889,921
  have eq2028 (X0 X3 : G) : (X3 ◇ (X0 ◇ X0)) = X3 := superpose eq1429 eq1914 -- forward demodulation 1914,1429
  have eq2048 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ ((((X1 ◇ X1) ◇ X3) ◇ (X0 ◇ X0)) ◇ (X4 ◇ X4))) = X3 := superpose eq921 eq1970 -- forward demodulation 1970,921
  have eq2058 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0)))) ◇ ((((X0 ◇ X0) ◇ X4) ◇ X2) ◇ (X5 ◇ X5))) = X4 := superpose eq921 eq1989 -- forward demodulation 1989,921
  have eq2065 (X0 X1 X2 X3 : G) : (((((X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X3 := superpose eq921 eq2010 -- forward demodulation 2010,921
  have eq2068 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq921 eq2014 -- forward demodulation 2014,921
  have eq2087 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ (((X1 ◇ X1) ◇ X3) ◇ (X0 ◇ X0))) = X3 := superpose eq2028 eq2048 -- forward demodulation 2048,2028
  have eq2096 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0)))) ◇ (((X0 ◇ X0) ◇ X4) ◇ X2)) = X4 := superpose eq2028 eq2058 -- forward demodulation 2058,2028
  have eq2103 (X0 X1 X2 X3 : G) : ((((X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq2028 eq2065 -- forward demodulation 2065,2028
  have eq2104 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) = X0 := superpose eq2028 eq2068 -- forward demodulation 2068,2028
  have eq2121 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ ((X1 ◇ X1) ◇ X3)) = X3 := superpose eq2028 eq2087 -- forward demodulation 2087,2028
  have eq2130 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ (X3 ◇ X3))) ◇ (((X0 ◇ X0) ◇ X4) ◇ X2)) = X4 := superpose eq2028 eq2096 -- forward demodulation 2096,2028
  have eq2135 (X0 X1 X2 X3 : G) : (((X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3)) = X3 := superpose eq2028 eq2103 -- forward demodulation 2103,2028
  have eq2143 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))) ◇ ((X1 ◇ X1) ◇ X3)) = X3 := superpose eq2028 eq2121 -- forward demodulation 2121,2028
  have eq2152 (X0 X1 X2 X4 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ X4) ◇ X2)) = X4 := superpose eq2028 eq2130 -- forward demodulation 2130,2028
  have eq2157 (X0 X1 X2 X3 : G) : (((X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)))) ◇ ((X0 ◇ X0) ◇ X3)) = X3 := superpose eq2028 eq2135 -- forward demodulation 2135,2028
  have eq2161 (X0 X1 X3 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X3)) = X3 := superpose eq2028 eq2143 -- forward demodulation 2143,2028
  have eq2169 (X0 X1 X2 X4 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X2) ◇ (((X0 ◇ X0) ◇ X4) ◇ X2)) = X4 := superpose eq2028 eq2152 -- forward demodulation 2152,2028
  have eq2172 (X0 X3 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X3)) = X3 := superpose eq571 eq2157 -- forward demodulation 2157,571
  have eq2175 (X0 X1 X3 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X3)) = X3 := superpose eq2028 eq2161 -- forward demodulation 2161,2028
  have eq2180 (X0 X1 X2 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ (((X0 ◇ X0) ◇ X4) ◇ X2)) = X4 := superpose eq2028 eq2169 -- forward demodulation 2169,2028
  have eq2181 (X0 X3 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X3)) = X3 := superpose eq2028 eq2172 -- forward demodulation 2172,2028
  have eq2183 (X0 X1 X3 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X3)) = X3 := superpose eq2028 eq2175 -- forward demodulation 2175,2028
  have eq2361 (X0 X1 X2 X3 X4 : G) : (X3 ◇ ((((X0 ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2)))) ◇ X4) ◇ (((((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2))) ◇ (((X0 ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2)))) ◇ (X0 ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2))))) ◇ ((X1 ◇ X1) ◇ X0))) ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0)))) = X4 := superpose eq64 eq10 -- superposition 10,64
  have eq2492 (X0 X1 X2 X3 X4 : G) : (X3 ◇ ((((X0 ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X2 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2)))) ◇ X4) ◇ (((((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X2 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2))) ◇ (((X0 ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X2 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2)))) ◇ (X0 ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X2 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2))))) ◇ ((X1 ◇ X1) ◇ X0))) ◇ X3)) ◇ (X2 ◇ X2))) = X4 := superpose eq2028 eq2361 -- forward demodulation 2361,2028
  have eq2699 (X0 X1 X2 X3 X4 : G) : (X3 ◇ (((X0 ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X2 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2)))) ◇ X4) ◇ (((((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X2 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2))) ◇ (((X0 ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X2 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2)))) ◇ (X0 ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X2 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2))))) ◇ ((X1 ◇ X1) ◇ X0))) ◇ X3))) = X4 := superpose eq2028 eq2492 -- forward demodulation 2492,2028
  have eq2798 (X0 X1 X2 X3 X4 : G) : (X3 ◇ (((X0 ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X2 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2)))) ◇ X4) ◇ ((X2 ◇ X2) ◇ X3))) = X4 := superpose eq822 eq2699 -- forward demodulation 2699,822
  have eq2870 (X0 X2 X3 X4 : G) : (X3 ◇ (((X0 ◇ X0) ◇ X4) ◇ ((X2 ◇ X2) ◇ X3))) = X4 := superpose eq2180 eq2798 -- forward demodulation 2798,2180
  have eq3118 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)))) = X2 := superpose eq2028 eq32 -- superposition 32,2028
  have eq3129 (X0 X2 X3 : G) : ((X2 ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)) = X2 := superpose eq2183 eq3118 -- forward demodulation 3118,2183
  have eq3530 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) ◇ ((X4 ◇ X4) ◇ X2)) = (((((X5 ◇ X5) ◇ X1) ◇ (X5 ◇ (X3 ◇ X3))) ◇ ((X6 ◇ X6) ◇ X5)) ◇ (X0 ◇ X1)) := superpose eq2028 eq19 -- superposition 19,2028
  have eq3580 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2))) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2)))) ◇ X7) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ ((X4 ◇ X1) ◇ ((X5 ◇ X5) ◇ X2)))) ◇ ((X8 ◇ X8) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2))))) = (X9 ◇ ((X7 ◇ ((X6 ◇ X6) ◇ X9)) ◇ ((X10 ◇ X10) ◇ (X6 ◇ X6)))) := superpose eq19 eq8 -- superposition 8,19
  have eq3584 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2))) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2)))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X7)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ ((X4 ◇ X1) ◇ ((X5 ◇ X5) ◇ X2)))) ◇ ((X8 ◇ X8) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2))))) = X7 := superpose eq19 eq38 -- superposition 38,19
  have eq3796 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ (X6 ◇ X6)) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X7)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ ((X4 ◇ X1) ◇ ((X5 ◇ X5) ◇ X2)))) ◇ ((X8 ◇ X8) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ (X6 ◇ X6)))) = X7 := superpose eq2028 eq3584 -- forward demodulation 3584,2028
  have eq3800 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2))) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2)))) ◇ X7) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ ((X4 ◇ X1) ◇ ((X5 ◇ X5) ◇ X2)))) ◇ ((X8 ◇ X8) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2))))) = (X9 ◇ ((X7 ◇ ((X6 ◇ X6) ◇ X9)) ◇ (X10 ◇ X10))) := superpose eq2028 eq3580 -- forward demodulation 3580,2028
  have eq3838 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) ◇ ((X4 ◇ X4) ◇ X2)) = (((((X5 ◇ X5) ◇ X1) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5)) ◇ (X0 ◇ X1)) := superpose eq2028 eq3530 -- forward demodulation 3530,2028
  have eq4105 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4)) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X7)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ ((X4 ◇ X1) ◇ ((X5 ◇ X5) ◇ X2)))) ◇ ((X8 ◇ X8) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4))) = X7 := superpose eq2028 eq3796 -- forward demodulation 3796,2028
  have eq4109 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2))) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2)))) ◇ X7) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ ((X4 ◇ X1) ◇ ((X5 ◇ X5) ◇ X2)))) ◇ ((X8 ◇ X8) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2))))) = (X9 ◇ (X7 ◇ ((X6 ◇ X6) ◇ X9))) := superpose eq2028 eq3800 -- forward demodulation 3800,2028
  have eq4134 (X0 X1 X2 X3 X4 X5 : G) : ((((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) ◇ ((X4 ◇ X4) ◇ X2)) = (((X5 ◇ X5) ◇ X1) ◇ (X0 ◇ X1)) := superpose eq3129 eq3838 -- forward demodulation 3838,3129
  have eq4364 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4)) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X7)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ ((X4 ◇ X1) ◇ ((X5 ◇ X5) ◇ X2)))) ◇ X4) = X7 := superpose eq2183 eq4105 -- forward demodulation 4105,2183
  have eq4368 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ (X6 ◇ X6)) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ (X6 ◇ X6))) ◇ X7) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ ((X4 ◇ X1) ◇ ((X5 ◇ X5) ◇ X2)))) ◇ ((X8 ◇ X8) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ (X6 ◇ X6)))) = (X9 ◇ (X7 ◇ ((X6 ◇ X6) ◇ X9))) := superpose eq2028 eq4109 -- forward demodulation 4109,2028
  have eq4386 (X0 X1 X2 X4 X5 : G) : (((X5 ◇ X5) ◇ X1) ◇ (X0 ◇ X1)) = ((((X2 ◇ X2) ◇ X0) ◇ X2) ◇ ((X4 ◇ X4) ◇ X2)) := superpose eq2028 eq4134 -- forward demodulation 4134,2028
  have eq4568 (X0 X1 X2 X3 X4 X5 X7 : G) : ((X7 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ ((X4 ◇ X1) ◇ ((X5 ◇ X5) ◇ X2)))) ◇ X4) = X7 := superpose eq2183 eq4364 -- forward demodulation 4364,2183
  have eq4572 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X9 ◇ (X7 ◇ ((X6 ◇ X6) ◇ X9))) = (((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4)) ◇ X7) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ ((X4 ◇ X1) ◇ ((X5 ◇ X5) ◇ X2)))) ◇ ((X8 ◇ X8) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4))) := superpose eq2028 eq4368 -- forward demodulation 4368,2028
  have eq4584 (X0 X1 X2 X5 : G) : ((X2 ◇ X2) ◇ X0) = (((X5 ◇ X5) ◇ X1) ◇ (X0 ◇ X1)) := superpose eq3129 eq4386 -- forward demodulation 4386,3129
  have eq4721 (X0 X1 X2 X3 X4 X5 X6 X7 X9 : G) : (X9 ◇ (X7 ◇ ((X6 ◇ X6) ◇ X9))) = (((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4)) ◇ X7) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X0)) ◇ ((X4 ◇ X1) ◇ ((X5 ◇ X5) ◇ X2)))) ◇ X4) := superpose eq2183 eq4572 -- forward demodulation 4572,2183
  have eq4811 (X4 X6 X7 X9 : G) : (X9 ◇ (X7 ◇ ((X6 ◇ X6) ◇ X9))) = (((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X4)) ◇ X7) := superpose eq4568 eq4721 -- forward demodulation 4721,4568
  have eq4864 (X6 X7 X9 : G) : ((X6 ◇ X6) ◇ X7) = (X9 ◇ (X7 ◇ ((X6 ◇ X6) ◇ X9))) := superpose eq2180 eq4811 -- forward demodulation 4811,2180
  have eq6151 (X0 X1 X2 X3 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2))) ◇ X0) = X3 := superpose eq2104 eq38 -- superposition 38,2104
  have eq6220 (X0 X1 X2 X3 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ X3)) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0) = X3 := superpose eq2028 eq6151 -- forward demodulation 6151,2028
  have eq6273 (X0 X1 X3 : G) : ((X3 ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0) = X3 := superpose eq2183 eq6220 -- forward demodulation 6220,2183
  have eq6759 (X0 X1 : G) : (X0 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X0)) := superpose eq2181 eq32 -- superposition 32,2181
  have eq6760 (X0 X1 X2 X3 : G) : (X2 ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X2)) ◇ (X1 ◇ (X0 ◇ X0))) ◇ ((X3 ◇ X3) ◇ X1)) := superpose eq2181 eq8 -- superposition 8,2181
  have eq6793 (X0 X1 X2 X3 : G) : (X2 ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X2)) ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)) := superpose eq2028 eq6760 -- forward demodulation 6760,2028
  have eq6842 (X0 X1 X2 : G) : (X2 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X2)) := superpose eq3129 eq6793 -- forward demodulation 6793,3129
  have eq8717 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X4)))) ◇ (X1 ◇ (X3 ◇ X3))) ◇ ((X5 ◇ X5) ◇ X1)) = (X4 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X3))) := superpose eq6273 eq8 -- superposition 8,6273
  have eq8720 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((X3 ◇ X3) ◇ (X1 ◇ X2))) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1)))) := superpose eq6273 eq32 -- superposition 32,6273
  have eq8721 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((X3 ◇ X3) ◇ (X1 ◇ X2))) = ((X0 ◇ ((X4 ◇ X4) ◇ X1)) ◇ X2) := superpose eq6842 eq8720 -- forward demodulation 8720,6842
  have eq8724 (X0 X1 X2 X3 X4 X5 X6 : G) : (X4 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X3))) = ((((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X4)))) ◇ X1) ◇ ((X5 ◇ X5) ◇ X1)) := superpose eq2028 eq8717 -- forward demodulation 8717,2028
  have eq8793 (X0 X1 X2 X4 : G) : (X0 ◇ (X2 ◇ X1)) = ((X0 ◇ ((X4 ◇ X4) ◇ X1)) ◇ X2) := superpose eq6842 eq8721 -- forward demodulation 8721,6842
  have eq8794 (X0 X1 X2 X3 X4 X6 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X4)))) = (X4 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X3))) := superpose eq3129 eq8724 -- forward demodulation 8724,3129
  have eq8835 (X0 X2 X3 X4 X6 : G) : (X4 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X3))) = (((X2 ◇ X2) ◇ (X3 ◇ X4)) ◇ X0) := superpose eq6842 eq8794 -- forward demodulation 8794,6842
  have eq8850 (X0 X3 X4 X6 : G) : (X4 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X3))) = ((X4 ◇ X3) ◇ X0) := superpose eq6842 eq8835 -- forward demodulation 8835,6842
  have eq9070 (X0 X1 X2 : G) : ((X2 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X2 := superpose eq6759 eq6273 -- superposition 6273,6759
  have eq20869 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq4584 eq1428 -- superposition 1428,4584
  have eq22028 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X2 ◇ X2) ◇ (X1 ◇ ((X0 ◇ X0) ◇ sK0))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq4864 eq20869 -- superposition 20869,4864
  have eq22112 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ (X1 ◇ ((X0 ◇ X0) ◇ sK0))) ◇ (sK2 ◇ X1)) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq8793 eq22028 -- forward demodulation 22028,8793
  have eq22194 (X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X2 ◇ X2) ◇ sK0) ◇ X1) ◇ (sK2 ◇ X1)) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq8850 eq22112 -- forward demodulation 22112,8850
  have eq24568 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq9070 eq22194 -- superposition 22194,9070
  subsumption eq24568 eq2870

theorem Equation42323216_implies_Equation44445959 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation44445959 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation44446330_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation44446330 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ X0) ◇ ((X5 ◇ X5) ◇ X3))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ X3)))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ (((((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ (X3 ◇ X3))) ◇ ((X0 ◇ X0) ◇ X5)) ◇ X1)) ◇ X0)) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq13 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ (X1 ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X1) ◇ (((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X0) ◇ X3)) ◇ ((X6 ◇ X6) ◇ X4)))))) = X4 := superpose eq6 eq10 -- superposition 10,6
  have eq15 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ (X3 ◇ X3))) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ (X3 ◇ X3))) ◇ ((X0 ◇ X0) ◇ X2))) ◇ X4) ◇ (((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ (X3 ◇ X3))) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((X5 ◇ X5) ◇ (X0 ◇ (X4 ◇ ((X6 ◇ X6) ◇ X5)))))) = X5 := superpose eq6 eq10 -- superposition 10,6
  have eq18 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X2 ◇ X2)) = (((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ ((((X0 ◇ X0) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))) ◇ (((X3 ◇ X3) ◇ X1) ◇ X0)))) := superpose eq6 eq10 -- superposition 10,6
  have eq22 (X0 X1 X2 : G) : ((((((X1 ◇ X1) ◇ X2) ◇ (X2 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X2 ◇ X2))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0))) = X2 := superpose eq6 eq10 -- superposition 10,6
  have eq23 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0)))) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X2))) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq78 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ X0) = (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)))) ◇ X0) := superpose eq6 eq23 -- superposition 23,6
  have eq110 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ ((X0 ◇ X0) ◇ (X3 ◇ X3))) ◇ ((((X4 ◇ X4) ◇ X3) ◇ X0) ◇ X2)) = X3 := superpose eq9 eq11 -- superposition 11,9
  have eq290 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X1) := superpose eq110 eq78 -- superposition 78,110
  have eq417 (X0 X1 X2 X3 : G) : (X2 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X3 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X3))) = X0 := superpose eq290 eq6 -- superposition 6,290
  have eq474 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1)) ◇ ((X3 ◇ X3) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))))) = X3 := superpose eq290 eq6 -- superposition 6,290
  have eq1633 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq22 eq22 -- superposition 22,22
  have eq1654 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq9 eq22 -- superposition 22,9
  have eq1658 (X0 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = ((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ (X0 ◇ X0)) := superpose eq22 eq22 -- superposition 22,22
  have eq1759 (X0 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq22 eq1658 -- forward demodulation 1658,22
  have eq1761 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq1654 eq1633 -- forward demodulation 1633,1654
  have eq1762 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq1654 eq1761 -- forward demodulation 1761,1654
  have eq1768 (X0 X1 X2 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = X0 := superpose eq1762 eq6 -- superposition 6,1762
  have eq1957 (X0 X1 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X1) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X1) := superpose eq1759 eq290 -- superposition 290,1759
  have eq1980 (X0 X1 X2 X3 : G) : (X1 ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X2) ◇ (X3 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X3))) = X2 := superpose eq1759 eq6 -- superposition 6,1759
  have eq2730 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = X0 := superpose eq290 eq1768 -- superposition 1768,290
  have eq4429 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq1762 eq2730 -- superposition 2730,1762
  have eq4433 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq1759 eq4429 -- forward demodulation 4429,1759
  have eq4434 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq1762 eq4433 -- forward demodulation 4433,1762
  have eq4713 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq4434 eq1759 -- superposition 1759,4434
  have eq4736 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq4434 eq1957 -- superposition 1957,4434
  have eq4889 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq290 eq4736 -- forward demodulation 4736,290
  have eq4899 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq4713 eq4889 -- forward demodulation 4889,4713
  have eq5269 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X1) := superpose eq4899 eq290 -- superposition 290,4899
  have eq12040 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ ((X3 ◇ X3) ◇ X0)))) ◇ (X0 ◇ X1)) = X2 := superpose eq15 eq11 -- superposition 11,15
  have eq12303 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X2 ◇ X2))) = X2 := superpose eq12040 eq22 -- superposition 22,12040
  have eq12893 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq4434 eq12303 -- superposition 12303,4434
  have eq12913 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) := superpose eq12303 eq18 -- superposition 18,12303
  have eq12981 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq4899 eq12913 -- forward demodulation 12913,4899
  have eq13003 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq12893 eq12981 -- forward demodulation 12981,12893
  have eq13354 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ ((X2 ◇ X2) ◇ X0)))) = X1 := superpose eq13003 eq12040 -- superposition 12040,13003
  have eq13388 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := superpose eq13003 eq474 -- superposition 474,13003
  have eq14020 (X0 X1 X2 : G) : (X1 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))))) = X1 := superpose eq13388 eq1980 -- superposition 1980,13388
  have eq14101 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq13388 eq7 -- superposition 7,13388
  have eq14156 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X0))) = X3 := superpose eq13388 eq12303 -- superposition 12303,13388
  have eq14224 (X0 X1 X2 : G) : (X1 ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))) = X1 := superpose eq14156 eq14020 -- forward demodulation 14020,14156
  have eq14308 (X1 X2 : G) : (X1 ◇ (X2 ◇ X2)) = X1 := superpose eq12893 eq14224 -- forward demodulation 14224,12893
  have eq14964 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ X0)))) ◇ X0) = X2 := superpose eq14308 eq12040 -- superposition 12040,14308
  have eq15003 (X0 X1 X2 X3 : G) : (X1 ◇ (((((X0 ◇ X0) ◇ (X2 ◇ X2)) ◇ X0) ◇ ((X3 ◇ X3) ◇ X1)) ◇ (X0 ◇ X0))) = X0 := superpose eq14308 eq417 -- superposition 417,14308
  have eq15010 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq14308 eq12303 -- superposition 12303,14308
  have eq15078 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ (X2 ◇ X2)) ◇ X0) ◇ ((X3 ◇ X3) ◇ X1))) = X0 := superpose eq14308 eq15003 -- forward demodulation 15003,14308
  have eq15086 (X0 X2 X3 : G) : ((X2 ◇ ((X3 ◇ X3) ◇ X0)) ◇ X0) = X2 := superpose eq15010 eq14964 -- forward demodulation 14964,15010
  have eq15107 (X0 X1 X2 X3 : G) : (X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X3) ◇ X1))) = X0 := superpose eq5269 eq15078 -- forward demodulation 15078,5269
  have eq16155 (X0 X1 X3 : G) : ((X1 ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)) = X1 := superpose eq15010 eq15086 -- superposition 15086,15010
  have eq17241 (X0 X1 : G) : (X0 ◇ X1) = ((X1 ◇ X1) ◇ (X1 ◇ X0)) := superpose eq16155 eq13354 -- superposition 13354,16155
  have eq17282 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X2))) := superpose eq13354 eq15010 -- superposition 15010,13354
  have eq17409 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X2 ◇ X2) ◇ (X0 ◇ X1)) := superpose eq17241 eq15010 -- superposition 15010,17241
  have eq17411 (X0 X1 X2 : G) : ((X2 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X2 := superpose eq17241 eq16155 -- superposition 16155,17241
  have eq17869 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1)))) = (X0 ◇ (X2 ◇ X1)) := superpose eq12040 eq17411 -- superposition 17411,12040
  have eq18038 (X0 X1 X2 X3 : G) : (X0 ◇ (X2 ◇ X1)) = ((X0 ◇ ((X3 ◇ X3) ◇ X1)) ◇ X2) := superpose eq17409 eq17869 -- forward demodulation 17869,17409
  have eq20283 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (sK0 ◇ ((X1 ◇ X1) ◇ X0))) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq17282 eq14101 -- superposition 14101,17282
  have eq20543 (X0 X1 X2 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (((((X3 ◇ X3) ◇ sK0) ◇ (X4 ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ ((sK0 ◇ sK0) ◇ X4)) ◇ ((X5 ◇ X5) ◇ X0)))) ◇ X0) ◇ sK2) ◇ (((X6 ◇ X6) ◇ sK1) ◇ sK2))) := superpose eq13 eq20283 -- superposition 20283,13
  have eq20637 (X0 X1 X2 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ (((((((((X3 ◇ X3) ◇ sK0) ◇ (X4 ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ ((sK0 ◇ sK0) ◇ X4)) ◇ ((X5 ◇ X5) ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X0) ◇ sK2) ◇ (((X6 ◇ X6) ◇ sK1) ◇ sK2))) := superpose eq17409 eq20543 -- forward demodulation 20543,17409
  have eq20781 (X0 X2 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ ((((((((X3 ◇ X3) ◇ sK0) ◇ (X4 ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ ((sK0 ◇ sK0) ◇ X4)) ◇ ((X5 ◇ X5) ◇ X0)) ◇ (X0 ◇ (X2 ◇ X2))) ◇ sK2) ◇ (((X6 ◇ X6) ◇ sK1) ◇ sK2))) := superpose eq18038 eq20637 -- forward demodulation 20637,18038
  have eq20877 (X0 X2 X3 X4 X6 : G) : sK0 ≠ (sK1 ◇ (((((((X3 ◇ X3) ◇ sK0) ◇ (X4 ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ ((sK0 ◇ sK0) ◇ X4)) ◇ ((X0 ◇ (X2 ◇ X2)) ◇ X0)) ◇ sK2) ◇ (((X6 ◇ X6) ◇ sK1) ◇ sK2))) := superpose eq18038 eq20781 -- forward demodulation 20781,18038
  have eq20954 (X0 X2 X3 X4 X6 : G) : sK0 ≠ (sK1 ◇ ((((((X3 ◇ X3) ◇ sK0) ◇ (X4 ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ (((X0 ◇ (X2 ◇ X2)) ◇ X0) ◇ X4)) ◇ sK2) ◇ (((X6 ◇ X6) ◇ sK1) ◇ sK2))) := superpose eq18038 eq20877 -- forward demodulation 20877,18038
  have eq21017 (X0 X2 X3 X4 X6 : G) : sK0 ≠ (sK1 ◇ ((((((X3 ◇ X3) ◇ sK0) ◇ (X4 ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ ((X0 ◇ X0) ◇ X4)) ◇ sK2) ◇ (((X6 ◇ X6) ◇ sK1) ◇ sK2))) := superpose eq14308 eq20954 -- forward demodulation 20954,14308
  have eq21068 (X2 X3 X4 X6 : G) : sK0 ≠ (sK1 ◇ (((((X3 ◇ X3) ◇ sK0) ◇ (X4 ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ (sK2 ◇ X4)) ◇ (((X6 ◇ X6) ◇ sK1) ◇ sK2))) := superpose eq18038 eq21017 -- forward demodulation 21017,18038
  have eq21109 (X3 X4 X6 : G) : sK0 ≠ (sK1 ◇ (((((X3 ◇ X3) ◇ sK0) ◇ X4) ◇ (sK2 ◇ X4)) ◇ (((X6 ◇ X6) ◇ sK1) ◇ sK2))) := superpose eq14308 eq21068 -- forward demodulation 21068,14308
  have eq21512 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq17411 eq21109 -- superposition 21109,17411
  subsumption eq21512 eq15107

theorem Equation42323216_implies_Equation44446330 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation44446330 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation44446361_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation44446361 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ X0) ◇ (X4 ◇ (X2 ◇ X2))) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X4)) = (X1 ◇ ((X0 ◇ (X5 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X5))) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X2)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ X0) ◇ ((((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X2))) ◇ X3))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3) ◇ (X0 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3)) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X3 ◇ ((X1 ◇ X1) ◇ X2)))))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ (((((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X5)) ◇ X1)) ◇ X0)) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X6 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X3 ◇ X3)) ◇ (X7 ◇ X6)) ◇ ((X6 ◇ X6) ◇ X7))) = (((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (X4 ◇ (X5 ◇ X5))) ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ X4)) := superpose eq8 eq8 -- superposition 8,8
  have eq22 (X0 X1 X2 X6 X7 : G) : (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2))) = (X6 ◇ ((X1 ◇ (X7 ◇ X6)) ◇ ((X6 ◇ X6) ◇ X7))) := superpose eq8 eq8 -- superposition 8,8
  have eq26 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X3)) = (((X2 ◇ X2) ◇ X5) ◇ (X0 ◇ ((((X2 ◇ X2) ◇ X5) ◇ ((X2 ◇ X2) ◇ X5)) ◇ (((X6 ◇ X6) ◇ X0) ◇ (X5 ◇ X2))))) := superpose eq6 eq8 -- superposition 8,6
  have eq30 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X3)) = (X5 ◇ ((X2 ◇ (((((X6 ◇ X6) ◇ X0) ◇ (X7 ◇ (X5 ◇ X5))) ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ X7)) ◇ X5)) ◇ X0)) := superpose eq6 eq8 -- superposition 8,6
  have eq35 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq36 (X0 X1 X2 X3 X4 : G) : (X3 ◇ (X4 ◇ X4)) = (X3 ◇ ((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2))) ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X4 ◇ X4))))) := superpose eq8 eq6 -- superposition 6,8
  have eq38 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X4 ◇ X4)) = (X3 ◇ (((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) := superpose eq8 eq6 -- superposition 6,8
  have eq41 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X4 ◇ ((((X5 ◇ X5) ◇ X6) ◇ (((X1 ◇ (X7 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X7)) ◇ X4)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2)))) = X6 := superpose eq8 eq6 -- superposition 6,8
  have eq42 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ (X6 ◇ (X5 ◇ X5))) ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ X6)) = (X4 ◇ ((((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2)) ◇ (X7 ◇ X4)) ◇ ((X4 ◇ X4) ◇ X7))) := superpose eq8 eq6 -- superposition 6,8
  have eq43 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X3)) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq47 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X3) = (((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (X4 ◇ (X5 ◇ X5))) ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ X4)) := superpose eq6 eq12 -- forward demodulation 12,6
  have eq94 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X0) = ((X3 ◇ X3) ◇ X0) := superpose eq6 eq35 -- superposition 35,6
  have eq95 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2))) = X1 := superpose eq8 eq35 -- superposition 35,8
  have eq226 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq94 eq7 -- superposition 7,94
  have eq240 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X4 ◇ X5)) ◇ ((X5 ◇ X5) ◇ X4)) ◇ ((X0 ◇ X0) ◇ ((((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X4 ◇ X5)) ◇ ((X5 ◇ X5) ◇ X4)) ◇ ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X4 ◇ X5)) ◇ ((X5 ◇ X5) ◇ X4))) ◇ X5))) = X3 := superpose eq94 eq9 -- superposition 9,94
  have eq267 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ ((X3 ◇ (X4 ◇ X2)) ◇ ((X2 ◇ X2) ◇ X4)))) = X3 := superpose eq94 eq35 -- superposition 35,94
  have eq321 (X0 X1 X2 X3 X4 X5 : G) : (((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X5 ◇ X5) ◇ (X5 ◇ X5))) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X5)) ◇ ((((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X5 ◇ X5) ◇ (X5 ◇ X5))) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X5 ◇ X5) ◇ (X5 ◇ X5)))) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)))))) = X4 := superpose eq8 eq10 -- superposition 10,8
  have eq367 (X1 X3 X4 X5 : G) : (((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X5 ◇ X5) ◇ (X5 ◇ X5))) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X5)) ◇ (X1 ◇ X1))) = X4 := superpose eq35 eq321 -- forward demodulation 321,35
  have eq522 (X0 X1 X2 : G) : (X1 ◇ X1) = (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (X0 ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)))) := superpose eq22 eq10 -- superposition 10,22
  have eq530 (X1 : G) : (X1 ◇ X1) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) := superpose eq267 eq522 -- forward demodulation 522,267
  have eq541 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq94 eq226 -- superposition 226,94
  have eq588 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (X0 ◇ X0)) = X3 := superpose eq43 eq43 -- superposition 43,43
  have eq612 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ (X2 ◇ X2)) = (((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3)) ◇ (X4 ◇ X5)) ◇ ((X5 ◇ X5) ◇ X4)) ◇ ((X0 ◇ X0) ◇ ((((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3)) ◇ (X4 ◇ X5)) ◇ ((X5 ◇ X5) ◇ X4)) ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3)) ◇ (X4 ◇ X5)) ◇ ((X5 ◇ X5) ◇ X4))) ◇ X5))) := superpose eq43 eq9 -- superposition 9,43
  have eq650 (X2 X3 : G) : (X3 ◇ (X2 ◇ X2)) = X3 := superpose eq240 eq612 -- forward demodulation 612,240
  have eq655 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (X0 ◇ X0)) = X3 := superpose eq530 eq588 -- forward demodulation 588,530
  have eq664 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) = X3 := superpose eq650 eq655 -- forward demodulation 655,650
  have eq669 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq650 eq664 -- forward demodulation 664,650
  have eq674 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) = X3 := superpose eq650 eq669 -- forward demodulation 669,650
  have eq1042 (X0 X1 X2 X3 X4 X5 : G) : (X4 ◇ (X5 ◇ X5)) = (X4 ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2))) ◇ ((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ (X5 ◇ X5))))) := superpose eq94 eq36 -- superposition 36,94
  have eq1067 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)) ◇ ((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ (X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))))) ◇ ((((X6 ◇ X6) ◇ X7) ◇ X1) ◇ ((((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)) ◇ ((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ (X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)) ◇ ((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ (X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5)))))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))))) = X7 := superpose eq36 eq9 -- superposition 9,36
  have eq1101 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2)) := superpose eq36 eq8 -- superposition 8,36
  have eq1125 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ (X3 ◇ X3))) ◇ ((X3 ◇ X3) ◇ X2)) := superpose eq650 eq1101 -- forward demodulation 1101,650
  have eq1159 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)) ◇ ((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ (X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))))) ◇ ((((X6 ◇ X6) ◇ X7) ◇ X1) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) = X7 := superpose eq674 eq1067 -- forward demodulation 1067,674
  have eq1183 (X0 X1 X2 X3 X4 X5 : G) : (X4 ◇ (X5 ◇ X5)) = (X4 ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2))) ◇ (X4 ◇ X4))) := superpose eq650 eq1042 -- forward demodulation 1042,650
  have eq1245 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) := superpose eq650 eq1125 -- forward demodulation 1125,650
  have eq1262 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)) ◇ ((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ (X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))))) ◇ (((X6 ◇ X6) ◇ X7) ◇ X1)) = X7 := superpose eq650 eq1159 -- forward demodulation 1159,650
  have eq1280 (X0 X1 X2 X3 X4 X5 : G) : (X4 ◇ (X5 ◇ X5)) = (X4 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2)))) := superpose eq650 eq1183 -- forward demodulation 1183,650
  have eq1341 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) := superpose eq650 eq1245 -- forward demodulation 1245,650
  have eq1357 (X0 X1 X2 X4 X6 X7 : G) : (((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)) ◇ (X4 ◇ X4)) ◇ (((X6 ◇ X6) ◇ X7) ◇ X1)) = X7 := superpose eq35 eq1262 -- forward demodulation 1262,35
  have eq1374 (X0 X1 X2 X3 X4 X5 : G) : (X4 ◇ (X5 ◇ X5)) = (X4 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ ((X3 ◇ X3) ◇ X2)))) := superpose eq650 eq1280 -- forward demodulation 1280,650
  have eq1437 (X0 X1 X2 X6 X7 : G) : ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2)) ◇ (((X6 ◇ X6) ◇ X7) ◇ X1)) = X7 := superpose eq650 eq1357 -- forward demodulation 1357,650
  have eq1447 (X0 X1 X2 X3 X4 X5 : G) : (X4 ◇ (X5 ◇ X5)) = (X4 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)))) := superpose eq650 eq1374 -- forward demodulation 1374,650
  have eq1498 (X0 X1 X6 X7 : G) : (((X0 ◇ X0) ◇ X1) ◇ (((X6 ◇ X6) ◇ X7) ◇ X1)) = X7 := superpose eq650 eq1437 -- forward demodulation 1437,650
  have eq1501 (X0 X1 X2 X3 X4 : G) : (X4 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)))) = X4 := superpose eq650 eq1447 -- forward demodulation 1447,650
  have eq1583 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2))) ◇ sK1) ◇ sK2))) := superpose eq8 eq541 -- superposition 541,8
  have eq2422 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (X6 ◇ (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ (((X7 ◇ X7) ◇ X6) ◇ (X0 ◇ X0))))) = X2 := superpose eq47 eq10 -- superposition 10,47
  have eq2459 (X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (X6 ◇ (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((X7 ◇ X7) ◇ X6)))) = X2 := superpose eq650 eq2422 -- forward demodulation 2422,650
  have eq2702 (X1 X2 X3 X4 X5 X6 : G) : ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (X6 ◇ X6)) = X2 := superpose eq674 eq2459 -- forward demodulation 2459,674
  have eq2927 (X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) ◇ (X2 ◇ (X1 ◇ X1)))) = X2 := superpose eq650 eq2702 -- forward demodulation 2702,650
  have eq3073 (X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) ◇ X2)) = X2 := superpose eq650 eq2927 -- forward demodulation 2927,650
  have eq3178 (X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) ◇ X2)) = X2 := superpose eq1341 eq3073 -- forward demodulation 3073,1341
  have eq3237 (X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) ◇ X2)) = X2 := superpose eq650 eq3178 -- forward demodulation 3178,650
  have eq3269 (X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((X3 ◇ X3) ◇ X5))) ◇ X2)) = X2 := superpose eq650 eq3237 -- forward demodulation 3237,650
  have eq3295 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X3))) ◇ sK1) ◇ sK2))) := superpose eq94 eq1583 -- superposition 1583,94
  have eq3829 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ (X4 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4)) = ((((X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)))) ◇ ((X5 ◇ X5) ◇ (X5 ◇ X5))) ◇ (((X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (X5 ◇ X5)) ◇ (X6 ◇ X6))) := superpose eq22 eq367 -- superposition 367,22
  have eq4106 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ (X4 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4)) = ((((X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)))) ◇ ((X5 ◇ X5) ◇ (X5 ◇ X5))) ◇ ((X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (X5 ◇ X5))) := superpose eq650 eq3829 -- forward demodulation 3829,650
  have eq4204 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ (X4 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4)) = ((((X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)))) ◇ ((X5 ◇ X5) ◇ (X5 ◇ X5))) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)))) := superpose eq650 eq4106 -- forward demodulation 4106,650
  have eq4289 (X1 X3 X4 : G) : ((X1 ◇ (X4 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X4)) = X1 := superpose eq267 eq4204 -- forward demodulation 4204,267
  have eq4352 (X1 X3 X4 : G) : ((X1 ◇ (X4 ◇ (X3 ◇ X3))) ◇ ((X3 ◇ X3) ◇ X4)) = X1 := superpose eq650 eq4289 -- forward demodulation 4289,650
  have eq4385 (X1 X3 X4 : G) : ((X1 ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) = X1 := superpose eq650 eq4352 -- forward demodulation 4352,650
  have eq4785 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4)) ◇ ((X5 ◇ (((X0 ◇ X0) ◇ (X6 ◇ X5)) ◇ ((X5 ◇ X5) ◇ X6))) ◇ (X4 ◇ ((X2 ◇ X2) ◇ X3)))) ◇ (X3 ◇ ((((((((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4)) ◇ ((X5 ◇ (((X0 ◇ X0) ◇ (X6 ◇ X5)) ◇ ((X5 ◇ X5) ◇ X6))) ◇ (X4 ◇ ((X2 ◇ X2) ◇ X3)))) ◇ ((((((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4)) ◇ ((X5 ◇ (((X0 ◇ X0) ◇ (X6 ◇ X5)) ◇ ((X5 ◇ X5) ◇ X6))) ◇ (X4 ◇ ((X2 ◇ X2) ◇ X3))))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1))))) = X4 := superpose eq38 eq10 -- superposition 10,38
  have eq4925 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4)) ◇ ((X5 ◇ (((X0 ◇ X0) ◇ (X6 ◇ X5)) ◇ ((X5 ◇ X5) ◇ X6))) ◇ (X4 ◇ ((X2 ◇ X2) ◇ X3)))) ◇ (X3 ◇ (X1 ◇ X1))) = X4 := superpose eq674 eq4785 -- forward demodulation 4785,674
  have eq5196 (X0 X2 X3 X4 X5 X6 : G) : (((((((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4)) ◇ ((X5 ◇ (((X0 ◇ X0) ◇ (X6 ◇ X5)) ◇ ((X5 ◇ X5) ◇ X6))) ◇ (X4 ◇ ((X2 ◇ X2) ◇ X3)))) ◇ X3) = X4 := superpose eq650 eq4925 -- forward demodulation 4925,650
  have eq5428 (X2 X3 X4 : G) : ((X4 ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3) = X4 := superpose eq3269 eq5196 -- forward demodulation 5196,3269
  have eq9147 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X1)) = (((((((X1 ◇ X1) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X1))) ◇ ((((X1 ◇ X1) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X1)))) ◇ X6) ◇ (X4 ◇ ((((((((X1 ◇ X1) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X1))) ◇ ((((X1 ◇ X1) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X1)))) ◇ X6) ◇ ((((((X1 ◇ X1) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X1))) ◇ ((((X1 ◇ X1) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X1)))) ◇ X6)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2))))) := superpose eq26 eq10 -- superposition 10,26
  have eq9305 (X1 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X1)) = (((((((X1 ◇ X1) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X1))) ◇ ((((X1 ◇ X1) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X1)))) ◇ X6) ◇ (X4 ◇ X1)) := superpose eq95 eq9147 -- forward demodulation 9147,95
  have eq9683 (X1 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X1)) = (((((X1 ◇ X1) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) ◇ X6) ◇ (X4 ◇ X1)) := superpose eq4385 eq9305 -- forward demodulation 9305,4385
  have eq10028 (X1 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ X6) ◇ (X4 ◇ X1)) = (((X1 ◇ X1) ◇ X6) ◇ (X4 ◇ X1)) := superpose eq4385 eq9683 -- forward demodulation 9683,4385
  have eq12049 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ ((X1 ◇ (((((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4)) ◇ X0)) ◇ X3))) ◇ (((((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ ((X9 ◇ X9) ◇ (X9 ◇ X9))) ◇ (((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ ((X9 ◇ X9) ◇ (X9 ◇ X9)))) ◇ (((X8 ◇ X8) ◇ X1) ◇ (((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ (X9 ◇ X9))))) = X7 := superpose eq30 eq43 -- superposition 43,30
  have eq12287 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ ((X1 ◇ (((((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4)) ◇ X0)) ◇ X3))) ◇ (((((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ ((X9 ◇ X9) ◇ (X9 ◇ X9))) ◇ (((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ ((X9 ◇ X9) ◇ (X9 ◇ X9)))) ◇ (((X8 ◇ X8) ◇ X1) ◇ ((X9 ◇ X9) ◇ (X9 ◇ X9))))) = X7 := superpose eq650 eq12049 -- forward demodulation 12049,650
  have eq12694 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ ((X1 ◇ (((((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4)) ◇ X0)) ◇ X3))) ◇ (((((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ ((X9 ◇ X9) ◇ (X9 ◇ X9))) ◇ (((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ ((X9 ◇ X9) ◇ (X9 ◇ X9)))) ◇ ((X8 ◇ X8) ◇ X1))) = X7 := superpose eq650 eq12287 -- forward demodulation 12287,650
  have eq13079 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ ((X1 ◇ (((((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4)) ◇ X0)) ◇ X3))) ◇ X1) = X7 := superpose eq674 eq12694 -- forward demodulation 12694,674
  have eq13461 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ ((X1 ◇ (((((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X4)) ◇ X0)) ◇ X3))) ◇ X1) = X7 := superpose eq650 eq13079 -- forward demodulation 13079,650
  have eq13822 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ ((X1 ◇ (((((X2 ◇ X2) ◇ X3) ◇ X4) ◇ ((X0 ◇ X0) ◇ X4)) ◇ X0)) ◇ X3))) ◇ X1) = X7 := superpose eq650 eq13461 -- forward demodulation 13461,650
  have eq14158 (X0 X1 X3 X5 X6 X7 : G) : ((((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ X7)) ◇ (X0 ◇ ((X1 ◇ (((X3 ◇ X3) ◇ X3) ◇ X0)) ◇ X3))) ◇ X1) = X7 := superpose eq1341 eq13822 -- forward demodulation 13822,1341
  have eq14448 (X0 X1 X3 X7 : G) : ((X7 ◇ (X0 ◇ ((X1 ◇ (((X3 ◇ X3) ◇ X3) ◇ X0)) ◇ X3))) ◇ X1) = X7 := superpose eq674 eq14158 -- forward demodulation 14158,674
  have eq17436 (X0 X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ ((((X4 ◇ (X5 ◇ (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))))))) ◇ (((((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))))) ◇ (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))))) ◇ X5)) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))))) ◇ (X0 ◇ X0))) = X2 := superpose eq41 eq10 -- superposition 10,41
  have eq17618 (X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((X4 ◇ (X5 ◇ (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))))))) ◇ (((((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))))) ◇ (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))))) ◇ X5)) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))))) = X2 := superpose eq650 eq17436 -- forward demodulation 17436,650
  have eq17915 (X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ ((X4 ◇ (X5 ◇ (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))))))) ◇ (((((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))))) ◇ (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))))) ◇ X5))) = X2 := superpose eq650 eq17618 -- forward demodulation 17618,650
  have eq18200 (X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ ((X4 ◇ (X5 ◇ (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))))))) ◇ ((((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))))) ◇ X5))) = X2 := superpose eq1501 eq17915 -- forward demodulation 17915,1501
  have eq18484 (X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ ((X4 ◇ (X5 ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))))) ◇ (((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ X5))) = X2 := superpose eq650 eq18200 -- forward demodulation 18200,650
  have eq18762 (X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ ((X4 ◇ (X5 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)))) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ X5))) = X2 := superpose eq4385 eq18484 -- forward demodulation 18484,4385
  have eq19034 (X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ ((X4 ◇ (X5 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ X5))) = X2 := superpose eq1341 eq18762 -- forward demodulation 18762,1341
  have eq19276 (X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ ((X4 ◇ (X5 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X5))) = X2 := superpose eq650 eq19034 -- forward demodulation 19034,650
  have eq19492 (X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ ((X4 ◇ (X5 ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ X5))) = X2 := superpose eq650 eq19276 -- forward demodulation 19276,650
  have eq19674 (X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ ((X4 ◇ X5) ◇ ((X1 ◇ X1) ◇ X5))) = X2 := superpose eq650 eq19492 -- forward demodulation 19492,650
  have eq19808 (X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ X4) = X2 := superpose eq4385 eq19674 -- forward demodulation 19674,4385
  have eq19902 (X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ X2)) ◇ X4) = X2 := superpose eq650 eq19808 -- forward demodulation 19808,650
  have eq20341 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X6 ◇ ((((((X7 ◇ X7) ◇ X1) ◇ (X8 ◇ (X9 ◇ X9))) ◇ (((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ X8)) ◇ (X10 ◇ X6)) ◇ ((X6 ◇ X6) ◇ X10))) = (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (((X2 ◇ X2) ◇ X0) ◇ (((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X5 ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X5)) ◇ X1)))) := superpose eq11 eq42 -- superposition 42,11
  have eq20665 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X8 ◇ (((X2 ◇ (X6 ◇ (X7 ◇ X7))) ◇ (X9 ◇ X8)) ◇ ((X8 ◇ X8) ◇ X9))) = (X6 ◇ ((X0 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X3)) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5))) ◇ ((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ (X7 ◇ X7))))) := superpose eq42 eq22 -- superposition 22,42
  have eq20666 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X2 ◇ (X7 ◇ (X8 ◇ X8))) = ((X6 ◇ X6) ◇ (X7 ◇ ((X0 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X3)) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5))) ◇ ((X7 ◇ X7) ◇ ((X8 ◇ X8) ◇ (X8 ◇ X8)))))) := superpose eq42 eq35 -- superposition 35,42
  have eq20696 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ ((X4 ◇ ((((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1)) ◇ ((((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ (((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8))) ◇ ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ (((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)))) ◇ (((((X9 ◇ X9) ◇ X0) ◇ (X10 ◇ (X11 ◇ X11))) ◇ (((X11 ◇ X11) ◇ (X11 ◇ X11)) ◇ X10)) ◇ ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ ((X7 ◇ X7) ◇ X8))))) ◇ (((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)))) ◇ X8)) := superpose eq42 eq30 -- superposition 30,42
  have eq20921 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ ((X4 ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1)) ◇ ((((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ (((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8))) ◇ ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ (((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)))) ◇ (((((X9 ◇ X9) ◇ X0) ◇ (X10 ◇ (X11 ◇ X11))) ◇ (((X11 ◇ X11) ◇ (X11 ◇ X11)) ◇ X10)) ◇ ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ ((X7 ◇ X7) ◇ X8)))))) ◇ X8)) := superpose eq650 eq20696 -- forward demodulation 20696,650
  have eq20951 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X2 ◇ (X7 ◇ (X8 ◇ X8))) = ((X6 ◇ X6) ◇ (X7 ◇ ((X0 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X3)) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5))) ◇ (X7 ◇ X7)))) := superpose eq650 eq20666 -- forward demodulation 20666,650
  have eq20952 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X8 ◇ (((X2 ◇ (X6 ◇ (X7 ◇ X7))) ◇ (X9 ◇ X8)) ◇ ((X8 ◇ X8) ◇ X9))) = (X6 ◇ ((X0 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X3)) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5))) ◇ (X6 ◇ X6))) := superpose eq650 eq20665 -- forward demodulation 20665,650
  have eq21255 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X6 ◇ ((((((X7 ◇ X7) ◇ X1) ◇ (X8 ◇ (X9 ◇ X9))) ◇ (((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ X8)) ◇ (X10 ◇ X6)) ◇ ((X6 ◇ X6) ◇ X10))) = (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (((X2 ◇ X2) ◇ X0) ◇ (((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X5 ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ X5)) ◇ X1)))) := superpose eq650 eq20341 -- forward demodulation 20341,650
  have eq21385 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ ((X4 ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1)) ◇ ((((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ (((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8))) ◇ ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ (((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)))) ◇ (((((X9 ◇ X9) ◇ X0) ◇ (X10 ◇ (X11 ◇ X11))) ◇ (((X11 ◇ X11) ◇ (X11 ◇ X11)) ◇ X10)) ◇ X8)))) ◇ X8)) := superpose eq674 eq20921 -- forward demodulation 20921,674
  have eq21415 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X2 ◇ (X7 ◇ (X8 ◇ X8))) = ((X6 ◇ X6) ◇ (X7 ◇ (X0 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X3)) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5))))) := superpose eq650 eq20951 -- forward demodulation 20951,650
  have eq21416 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X6 ◇ (X0 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X3)) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5)))) = (X8 ◇ (((X2 ◇ (X6 ◇ (X7 ◇ X7))) ◇ (X9 ◇ X8)) ◇ ((X8 ◇ X8) ◇ X9))) := superpose eq650 eq20952 -- forward demodulation 20952,650
  have eq21692 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X6 ◇ ((((((X7 ◇ X7) ◇ X1) ◇ (X8 ◇ (X9 ◇ X9))) ◇ (((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ X8)) ◇ (X10 ◇ X6)) ◇ ((X6 ◇ X6) ◇ X10))) = (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (((X2 ◇ X2) ◇ X0) ◇ (((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X5) ◇ ((X1 ◇ X1) ◇ X5)) ◇ X1)))) := superpose eq650 eq21255 -- forward demodulation 21255,650
  have eq21822 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ ((X4 ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1)) ◇ (((X8 ◇ X8) ◇ ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ (((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)))) ◇ (((((X9 ◇ X9) ◇ X0) ◇ (X10 ◇ (X11 ◇ X11))) ◇ (((X11 ◇ X11) ◇ (X11 ◇ X11)) ◇ X10)) ◇ X8)))) ◇ X8)) := superpose eq10028 eq21385 -- forward demodulation 21385,10028
  have eq21852 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X2 ◇ (X7 ◇ (X8 ◇ X8))) = ((X6 ◇ X6) ◇ (X7 ◇ (X0 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X4 ◇ X4) ◇ X3)) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5))))) := superpose eq650 eq21415 -- forward demodulation 21415,650
  have eq21853 (X0 X1 X2 X3 X4 X5 X6 X8 X9 : G) : (X6 ◇ (X0 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X3)) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5)))) = (X8 ◇ (((X2 ◇ X6) ◇ (X9 ◇ X8)) ◇ ((X8 ◇ X8) ◇ X9))) := superpose eq650 eq21416 -- forward demodulation 21416,650
  have eq22125 (X0 X1 X2 X4 X6 X7 X8 X9 X10 : G) : (X6 ◇ ((((((X7 ◇ X7) ◇ X1) ◇ (X8 ◇ (X9 ◇ X9))) ◇ (((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ X8)) ◇ (X10 ◇ X6)) ◇ ((X6 ◇ X6) ◇ X10))) = (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X4 ◇ X4)) ◇ X1)))) := superpose eq1341 eq21692 -- forward demodulation 21692,1341
  have eq22255 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ ((X4 ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1)) ◇ (((X8 ◇ X8) ◇ ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ (((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)))) ◇ (((((X9 ◇ X9) ◇ X0) ◇ (X10 ◇ (X11 ◇ X11))) ◇ ((X11 ◇ X11) ◇ X10)) ◇ X8)))) ◇ X8)) := superpose eq650 eq21822 -- forward demodulation 21822,650
  have eq22285 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X2 ◇ (X7 ◇ (X8 ◇ X8))) = ((X6 ◇ X6) ◇ (X7 ◇ (X0 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5))))) := superpose eq650 eq21852 -- forward demodulation 21852,650
  have eq22286 (X0 X1 X2 X3 X4 X5 X6 X8 X9 : G) : (X8 ◇ (((X2 ◇ X6) ◇ (X9 ◇ X8)) ◇ ((X8 ◇ X8) ◇ X9))) = (X6 ◇ (X0 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X4 ◇ X4) ◇ X3)) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5)))) := superpose eq650 eq21853 -- forward demodulation 21853,650
  have eq22553 (X0 X1 X2 X4 X6 X7 X8 X9 X10 : G) : (X6 ◇ ((((((X7 ◇ X7) ◇ X1) ◇ (X8 ◇ (X9 ◇ X9))) ◇ (((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ X8)) ◇ (X10 ◇ X6)) ◇ ((X6 ◇ X6) ◇ X10))) = (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (((X2 ◇ X2) ◇ X0) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X1)))) := superpose eq650 eq22125 -- forward demodulation 22125,650
  have eq22681 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ ((X4 ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1)) ◇ (((X8 ◇ X8) ◇ ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ (((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)))) ◇ (((((X9 ◇ X9) ◇ X0) ◇ X10) ◇ ((X11 ◇ X11) ◇ X10)) ◇ X8)))) ◇ X8)) := superpose eq650 eq22255 -- forward demodulation 22255,650
  have eq22711 (X0 X2 X5 X6 X7 X8 : G) : (X2 ◇ (X7 ◇ (X8 ◇ X8))) = ((X6 ◇ X6) ◇ (X7 ◇ (X0 ◇ ((((X2 ◇ X2) ◇ X2) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5))))) := superpose eq1341 eq22285 -- forward demodulation 22285,1341
  have eq22712 (X0 X1 X2 X3 X4 X5 X6 X8 X9 : G) : (X8 ◇ (((X2 ◇ X6) ◇ (X9 ◇ X8)) ◇ ((X8 ◇ X8) ◇ X9))) = (X6 ◇ (X0 ◇ ((((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5)))) := superpose eq650 eq22286 -- forward demodulation 22286,650
  have eq22964 (X0 X1 X2 X4 X6 X7 X8 X9 X10 : G) : (X6 ◇ ((((((X7 ◇ X7) ◇ X1) ◇ (X8 ◇ (X9 ◇ X9))) ◇ (((X9 ◇ X9) ◇ (X9 ◇ X9)) ◇ X8)) ◇ (X10 ◇ X6)) ◇ ((X6 ◇ X6) ◇ X10))) = (X0 ◇ ((X4 ◇ X4) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X4 ◇ X4) ◇ X1)))) := superpose eq650 eq22553 -- forward demodulation 22553,650
  have eq23089 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ ((X4 ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1)) ◇ (((X8 ◇ X8) ◇ ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ (((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)))) ◇ (((X0 ◇ X0) ◇ X0) ◇ X8)))) ◇ X8)) := superpose eq1341 eq22681 -- forward demodulation 22681,1341
  have eq23118 (X2 X6 X7 X8 : G) : (X2 ◇ (X7 ◇ (X8 ◇ X8))) = ((X6 ◇ X6) ◇ (X7 ◇ X2)) := superpose eq6 eq22711 -- forward demodulation 22711,6
  have eq23119 (X0 X2 X5 X6 X8 X9 : G) : (X8 ◇ (((X2 ◇ X6) ◇ (X9 ◇ X8)) ◇ ((X8 ◇ X8) ◇ X9))) = (X6 ◇ (X0 ◇ ((((X2 ◇ X2) ◇ X2) ◇ (X5 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X5)))) := superpose eq1341 eq22712 -- forward demodulation 22712,1341
  have eq23350 (X0 X1 X2 X4 X6 X7 X8 X9 X10 : G) : (X6 ◇ ((((((X7 ◇ X7) ◇ X1) ◇ (X8 ◇ (X9 ◇ X9))) ◇ ((X9 ◇ X9) ◇ X8)) ◇ (X10 ◇ X6)) ◇ ((X6 ◇ X6) ◇ X10))) = (X0 ◇ ((X4 ◇ X4) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X4 ◇ X4) ◇ X1)))) := superpose eq650 eq22964 -- forward demodulation 22964,650
  have eq23449 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ ((X4 ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1)) ◇ ((X8 ◇ X8) ◇ (((X0 ◇ X0) ◇ X0) ◇ X8)))) ◇ X8)) := superpose eq1501 eq23089 -- forward demodulation 23089,1501
  have eq23474 (X2 X6 X7 : G) : (X2 ◇ X7) = ((X6 ◇ X6) ◇ (X7 ◇ X2)) := superpose eq650 eq23118 -- forward demodulation 23118,650
  have eq23475 (X2 X6 X8 X9 : G) : (X6 ◇ X2) = (X8 ◇ (((X2 ◇ X6) ◇ (X9 ◇ X8)) ◇ ((X8 ◇ X8) ◇ X9))) := superpose eq6 eq23119 -- forward demodulation 23119,6
  have eq23647 (X0 X1 X2 X4 X6 X7 X8 X9 X10 : G) : (X6 ◇ ((((((X7 ◇ X7) ◇ X1) ◇ X8) ◇ ((X9 ◇ X9) ◇ X8)) ◇ (X10 ◇ X6)) ◇ ((X6 ◇ X6) ◇ X10))) = (X0 ◇ ((X4 ◇ X4) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X4 ◇ X4) ◇ X1)))) := superpose eq650 eq23350 -- forward demodulation 23350,650
  have eq23735 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = ((((X7 ◇ X7) ◇ X8) ◇ ((X7 ◇ X7) ◇ X8)) ◇ ((X4 ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ ((X2 ◇ X2) ◇ X1)) ◇ ((X8 ◇ X8) ◇ (((X0 ◇ X0) ◇ X0) ◇ X8)))) ◇ X8)) := superpose eq650 eq23449 -- forward demodulation 23449,650
  have eq23887 (X0 X1 X2 X4 X7 X8 X9 : G) : (X0 ◇ ((X4 ◇ X4) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X4 ◇ X4) ◇ X1)))) = (((X9 ◇ X9) ◇ X8) ◇ (((X7 ◇ X7) ◇ X1) ◇ X8)) := superpose eq23475 eq23647 -- forward demodulation 23647,23475
  have eq23962 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = (X8 ◇ (X4 ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ ((X2 ◇ X2) ◇ X1)) ◇ ((X8 ◇ X8) ◇ (((X0 ◇ X0) ◇ X0) ◇ X8))))) := superpose eq23474 eq23735 -- forward demodulation 23735,23474
  have eq24083 (X0 X1 X2 X4 : G) : (X0 ◇ ((X4 ◇ X4) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X4 ◇ X4) ◇ X1)))) = X1 := superpose eq1498 eq23887 -- forward demodulation 23887,1498
  have eq24142 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = (X8 ◇ (X4 ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X2))) ◇ ((X2 ◇ X2) ◇ X1)) ◇ (X8 ◇ ((X0 ◇ X0) ◇ X0))))) := superpose eq23474 eq23962 -- forward demodulation 23962,23474
  have eq24276 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = (X8 ◇ (X4 ◇ (((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ (X8 ◇ ((X0 ◇ X0) ◇ X0))))) := superpose eq650 eq24142 -- forward demodulation 24142,650
  have eq24380 (X0 X3 X4 X5 X6 X8 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ X5)) = (X8 ◇ (X4 ◇ (X0 ◇ (X8 ◇ ((X0 ◇ X0) ◇ X0))))) := superpose eq4385 eq24276 -- forward demodulation 24276,4385
  have eq24441 (X0 X3 X4 X5 X6 X8 : G) : ((((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ ((X6 ◇ X6) ◇ X5)) = (X8 ◇ (X4 ◇ (X0 ◇ (X8 ◇ ((X0 ◇ X0) ◇ X0))))) := superpose eq650 eq24380 -- forward demodulation 24380,650
  have eq24474 (X0 X3 X4 X5 X6 X8 : G) : ((((X3 ◇ X3) ◇ X4) ◇ X5) ◇ ((X6 ◇ X6) ◇ X5)) = (X8 ◇ (X4 ◇ (X0 ◇ (X8 ◇ ((X0 ◇ X0) ◇ X0))))) := superpose eq650 eq24441 -- forward demodulation 24441,650
  have eq24494 (X0 X3 X4 X8 : G) : ((X3 ◇ X3) ◇ X4) = (X8 ◇ (X4 ◇ (X0 ◇ (X8 ◇ ((X0 ◇ X0) ◇ X0))))) := superpose eq4385 eq24474 -- forward demodulation 24474,4385
  have eq27842 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : sK0 ≠ (sK1 ◇ ((((X4 ◇ X4) ◇ sK0) ◇ sK2) ◇ ((((X5 ◇ ((((X1 ◇ X1) ◇ X6) ◇ ((X1 ◇ X1) ◇ X6)) ◇ (((X7 ◇ X7) ◇ X5) ◇ (X6 ◇ X1)))) ◇ (((X8 ◇ X8) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2))) ◇ (((X5 ◇ ((((X1 ◇ X1) ◇ X6) ◇ ((X1 ◇ X1) ◇ X6)) ◇ (((X7 ◇ X7) ◇ X5) ◇ (X6 ◇ X1)))) ◇ (X5 ◇ ((((X1 ◇ X1) ◇ X6) ◇ ((X1 ◇ X1) ◇ X6)) ◇ (((X7 ◇ X7) ◇ X5) ◇ (X6 ◇ X1))))) ◇ ((X1 ◇ X1) ◇ X6)))) ◇ sK1) ◇ sK2))) := superpose eq26 eq3295 -- superposition 3295,26
  have eq28059 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : sK0 ≠ (sK1 ◇ ((((X4 ◇ X4) ◇ sK0) ◇ sK2) ◇ ((((X5 ◇ ((((X1 ◇ X1) ◇ X6) ◇ ((X1 ◇ X1) ◇ X6)) ◇ (((X7 ◇ X7) ◇ X5) ◇ (X6 ◇ X1)))) ◇ (((X8 ◇ X8) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2))) ◇ (X6 ◇ (X1 ◇ X1)))) ◇ sK1) ◇ sK2))) := superpose eq23474 eq27842 -- forward demodulation 27842,23474
  have eq28151 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : sK0 ≠ (sK1 ◇ ((((X4 ◇ X4) ◇ sK0) ◇ sK2) ◇ ((((X5 ◇ ((((X1 ◇ X1) ◇ X6) ◇ ((X1 ◇ X1) ◇ X6)) ◇ (((X7 ◇ X7) ◇ X5) ◇ (X6 ◇ X1)))) ◇ (((X8 ◇ X8) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2))) ◇ X6)) ◇ sK1) ◇ sK2))) := superpose eq650 eq28059 -- forward demodulation 28059,650
  have eq28234 (X1 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((X4 ◇ X4) ◇ sK0) ◇ sK2) ◇ ((((X5 ◇ ((((X1 ◇ X1) ◇ X6) ◇ ((X1 ◇ X1) ◇ X6)) ◇ (((X7 ◇ X7) ◇ X5) ◇ (X6 ◇ X1)))) ◇ (X1 ◇ X6)) ◇ sK1) ◇ sK2))) := superpose eq95 eq28151 -- forward demodulation 28151,95
  have eq28297 (X1 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((X4 ◇ X4) ◇ sK0) ◇ sK2) ◇ ((((X5 ◇ ((X6 ◇ X1) ◇ ((X7 ◇ X7) ◇ X5))) ◇ (X1 ◇ X6)) ◇ sK1) ◇ sK2))) := superpose eq23474 eq28234 -- forward demodulation 28234,23474
  have eq43934 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ ((((X3 ◇ ((X1 ◇ (X4 ◇ X4)) ◇ ((X5 ◇ X5) ◇ X3))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq94 eq28297 -- superposition 28297,94
  have eq43940 (X0 X1 X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ ((((X3 ◇ (X1 ◇ ((X5 ◇ X5) ◇ X3))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq650 eq43934 -- forward demodulation 43934,650
  have eq139120 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ ((X0 ◇ (sK1 ◇ ((X1 ◇ X1) ◇ X0))) ◇ sK2))) := superpose eq5428 eq43940 -- superposition 43940,5428
  have eq141547 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X0) ◇ (sK1 ◇ (X0 ◇ X1))) ◇ sK2))) := superpose eq23474 eq139120 -- superposition 139120,23474
  have eq144993 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (X0 ◇ (sK2 ◇ (((X0 ◇ X0) ◇ X0) ◇ sK1))))) := superpose eq14448 eq141547 -- superposition 141547,14448
  have eq145199 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ ((((X2 ◇ X2) ◇ sK1) ◇ X0) ◇ (sK2 ◇ X0)))) := superpose eq19902 eq144993 -- superposition 144993,19902
  have eq146246 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ ((sK2 ◇ sK2) ◇ sK2))))) := superpose eq24494 eq145199 -- superposition 145199,24494
  have eq146249 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ ((sK0 ◇ sK0) ◇ sK0)))) := superpose eq1341 eq146246 -- forward demodulation 146246,1341
  have eq146390 : sK0 ≠ sK0 := superpose eq24083 eq146249 -- superposition 146249,24083
  subsumption eq146390 rfl

theorem Equation42323216_implies_Equation44446361 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation44446361 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation44446423_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation44446423 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ X0) ◇ (X4 ◇ (X2 ◇ X2))) ◇ ((X4 ◇ X4) ◇ X4)) = (X1 ◇ ((X0 ◇ (X5 ◇ X1)) ◇ ((X5 ◇ X5) ◇ X5))) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X3)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ X0) ◇ ((X3 ◇ X3) ◇ X3))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (((((X4 ◇ X4) ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ X3))) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ X3)))) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ X3)))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X6 ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)) ◇ (X7 ◇ X6)) ◇ ((X7 ◇ X7) ◇ X7))) = (((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2))) ◇ (X4 ◇ (X5 ◇ X5))) ◇ ((X4 ◇ X4) ◇ X4)) := superpose eq8 eq8 -- superposition 8,8
  have eq15 (X0 X1 X2 X6 X7 : G) : (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2))) = (X6 ◇ ((X1 ◇ (X7 ◇ X6)) ◇ ((X7 ◇ X7) ◇ X7))) := superpose eq8 eq8 -- superposition 8,8
  have eq16 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X3 ◇ X3) ◇ X3)) = (((((X5 ◇ X5) ◇ X0) ◇ (X6 ◇ X7)) ◇ ((X6 ◇ X6) ◇ X6)) ◇ ((X2 ◇ X0) ◇ ((X7 ◇ X7) ◇ X7))) := superpose eq6 eq8 -- superposition 8,6
  have eq25 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2)))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq31 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X3 ◇ X3) ◇ X3)) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq35 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X3) = (((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2))) ◇ (X4 ◇ (X5 ◇ X5))) ◇ ((X4 ◇ X4) ◇ X4)) := superpose eq6 eq11 -- forward demodulation 11,6
  have eq85 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X0) = ((X3 ◇ X3) ◇ X0) := superpose eq6 eq25 -- superposition 25,6
  have eq86 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ ((X2 ◇ X2) ◇ X2))) = X1 := superpose eq8 eq25 -- superposition 25,8
  have eq129 (X0 X1 X2 X3 X4 : G) : (((X3 ◇ X3) ◇ X1) ◇ (X2 ◇ ((X4 ◇ X4) ◇ X0))) = (((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq10 eq10 -- superposition 10,10
  have eq218 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq85 eq7 -- superposition 7,85
  have eq229 (X0 X1 X2 X3 X4 X5 : G) : (((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ (X5 ◇ X1)) ◇ ((X5 ◇ X5) ◇ X5)) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1))) = X4 := superpose eq85 eq9 -- superposition 9,85
  have eq299 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) ◇ ((((((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ (X5 ◇ (X0 ◇ X0))) ◇ ((X5 ◇ X5) ◇ X5)) ◇ ((((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ (X5 ◇ (X0 ◇ X0))) ◇ ((X5 ◇ X5) ◇ X5))) ◇ ((((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ (X5 ◇ (X0 ◇ X0))) ◇ ((X5 ◇ X5) ◇ X5)))) = X3 := superpose eq9 eq31 -- superposition 31,9
  have eq323 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ (X5 ◇ X5)) = (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X2)) ◇ (X3 ◇ X4)) ◇ ((X3 ◇ X3) ◇ X3)) ◇ ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ X4))) := superpose eq31 eq9 -- superposition 9,31
  have eq343 (X2 X5 : G) : (X2 ◇ (X5 ◇ X5)) = X2 := superpose eq229 eq323 -- forward demodulation 323,229
  have eq346 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X3 := superpose eq86 eq299 -- forward demodulation 299,86
  have eq349 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq343 eq346 -- forward demodulation 346,343
  have eq350 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) = X3 := superpose eq343 eq349 -- forward demodulation 349,343
  have eq357 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq85 eq218 -- superposition 218,85
  have eq429 (X0 X1 X2 X3 X4 : G) : (X3 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1))) = (X2 ◇ (((X1 ◇ X3) ◇ (X4 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X4))) := superpose eq85 eq15 -- superposition 15,85
  have eq512 (X1 X2 X3 X4 : G) : (X3 ◇ X1) = (X2 ◇ (((X1 ◇ X3) ◇ (X4 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X4))) := superpose eq350 eq429 -- forward demodulation 429,350
  have eq682 (X0 X1 X2 : G) : (X2 ◇ X1) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)))) := superpose eq129 eq25 -- superposition 25,129
  have eq784 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X2 ◇ X2) ◇ X1))) ◇ ((X3 ◇ X3) ◇ X4)) ◇ (X5 ◇ (X6 ◇ X6))) ◇ ((X5 ◇ X5) ◇ X5)) = X4 := superpose eq129 eq31 -- superposition 31,129
  have eq807 (X0 X1 X2 X3 X4 X5 : G) : ((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X2 ◇ X2) ◇ X1))) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) = X4 := superpose eq343 eq784 -- forward demodulation 784,343
  have eq896 (X0 X1 X2 : G) : (X2 ◇ X1) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X2)) := superpose eq350 eq682 -- forward demodulation 682,350
  have eq969 (X0 X1 X3 X4 X5 : G) : ((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X1) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) = X4 := superpose eq350 eq807 -- forward demodulation 807,350
  have eq1033 (X0 X1 X2 : G) : (X2 ◇ X1) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X2)) := superpose eq343 eq896 -- forward demodulation 896,343
  have eq1069 (X1 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) = X4 := superpose eq350 eq969 -- forward demodulation 969,350
  have eq1104 (X0 X1 X2 : G) : (X2 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X2)) := superpose eq343 eq1033 -- forward demodulation 1033,343
  have eq1116 (X4 X5 : G) : ((X4 ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) = X4 := superpose eq350 eq1069 -- forward demodulation 1069,350
  have eq1305 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X5 ◇ X5) ◇ (X6 ◇ ((X7 ◇ (((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2))) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X3 ◇ X3) ◇ X3))) ◇ ((((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2))) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X3 ◇ X3) ◇ X3)) ◇ X6)))) = X7 := superpose eq35 eq25 -- superposition 25,35
  have eq1367 (X0 X1 X2 X3 X4 X6 X7 : G) : (((X7 ◇ (((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2))) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X3 ◇ X3) ◇ X3))) ◇ ((((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2))) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X3 ◇ X3) ◇ X3)) ◇ X6)) ◇ X6) = X7 := superpose eq1104 eq1305 -- forward demodulation 1305,1104
  have eq1531 (X0 X1 X2 X3 X6 X7 : G) : (((X7 ◇ (((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2))) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3))) ◇ ((((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2))) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ X6)) ◇ X6) = X7 := superpose eq343 eq1367 -- forward demodulation 1367,343
  have eq1686 (X0 X1 X2 X6 X7 : G) : (((X7 ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2)))) ◇ ((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2))) ◇ X6)) ◇ X6) = X7 := superpose eq1116 eq1531 -- forward demodulation 1531,1116
  have eq1830 (X1 X6 X7 : G) : (((X7 ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X6)) ◇ X6) = X7 := superpose eq512 eq1686 -- forward demodulation 1686,512
  have eq1919 (X1 X6 X7 : G) : ((X7 ◇ ((X1 ◇ X1) ◇ X6)) ◇ X6) = X7 := superpose eq343 eq1830 -- forward demodulation 1830,343
  have eq9855 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ X0) ◇ (((X0 ◇ ((X4 ◇ X4) ◇ X1)) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))))) = X3 := superpose eq1919 eq6 -- superposition 6,1919
  have eq9884 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X2))) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X4)))) := superpose eq1919 eq25 -- superposition 25,1919
  have eq9887 (X0 X2 X3 X4 : G) : (X0 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X2))) = ((X0 ◇ ((X4 ◇ X4) ◇ X4)) ◇ X2) := superpose eq1104 eq9884 -- forward demodulation 9884,1104
  have eq9914 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ X0) ◇ (((X4 ◇ X4) ◇ X1) ◇ X0))) = X3 := superpose eq1104 eq9855 -- forward demodulation 9855,1104
  have eq9998 (X0 X2 X4 : G) : ((X0 ◇ ((X4 ◇ X4) ◇ X4)) ◇ X2) = (X0 ◇ (X2 ◇ X4)) := superpose eq1104 eq9887 -- forward demodulation 9887,1104
  have eq10650 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X3 ◇ X3) ◇ X3)) ◇ sK0) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq16 eq357 -- superposition 357,16
  have eq10689 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (sK0 ◇ X3)) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq9998 eq10650 -- forward demodulation 10650,9998
  have eq11157 (X0 X1 X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X3) ◇ (sK0 ◇ X3)) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq343 eq10689 -- forward demodulation 10689,343
  have eq11617 (X1 X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ ((((((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ X3) ◇ (sK0 ◇ X3)) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq1104 eq11157 -- forward demodulation 11157,1104
  have eq12065 (X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ (((((X2 ◇ X2) ◇ X3) ◇ (sK0 ◇ X3)) ◇ sK2) ◇ (((X5 ◇ X5) ◇ sK1) ◇ sK2))) := superpose eq343 eq11617 -- forward demodulation 11617,343
  have eq14068 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (sK0 ◇ (X1 ◇ X1))) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq85 eq12065 -- superposition 12065,85
  have eq14091 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq9914 eq14068 -- forward demodulation 14068,9914
  subsumption eq14091 eq343

theorem Equation42323216_implies_Equation44446423 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation44446423 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation44446458_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation44446458 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X3 ◇ X3) ◇ X0) ◇ (X4 ◇ (X2 ◇ X2))) ◇ ((X5 ◇ X5) ◇ X4)) = (X1 ◇ ((X0 ◇ (X6 ◇ X1)) ◇ ((X7 ◇ X7) ◇ X6))) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X3)) ◇ ((X4 ◇ X4) ◇ X2)) ◇ ((((X5 ◇ X5) ◇ X6) ◇ X0) ◇ ((X7 ◇ X7) ◇ X3))) = X6 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 : G) : (X4 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ X4))) = X1 := superpose eq6 eq6 -- superposition 6,6
  have eq24 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq12 eq6 -- superposition 6,12
  have eq83 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq24 eq12 -- superposition 12,24
  have eq95 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq24 eq7 -- superposition 7,24
  have eq110 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((X0 ◇ (X5 ◇ (X6 ◇ X6))) ◇ ((X7 ◇ X7) ◇ X5)) = (X8 ◇ (((((X2 ◇ X2) ◇ X0) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X1 ◇ X1))) ◇ (X9 ◇ X8)) ◇ ((X10 ◇ X10) ◇ X9))) := superpose eq12 eq8 -- superposition 8,12
  have eq278 (X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((X0 ◇ (X5 ◇ (X6 ◇ X6))) ◇ ((X7 ◇ X7) ◇ X5)) = (X8 ◇ (((((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))) ◇ (X9 ◇ X8)) ◇ ((X10 ◇ X10) ◇ X9))) := superpose eq83 eq110 -- forward demodulation 110,83
  have eq329 (X0 X2 X3 X5 X6 X7 X8 X9 X10 : G) : ((X0 ◇ (X5 ◇ (X6 ◇ X6))) ◇ ((X7 ◇ X7) ◇ X5)) = (X8 ◇ (((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)) ◇ (X9 ◇ X8)) ◇ ((X10 ◇ X10) ◇ X9))) := superpose eq83 eq278 -- forward demodulation 278,83
  have eq350 (X0 X2 X5 X6 X7 X8 X9 X10 : G) : ((X0 ◇ (X5 ◇ (X6 ◇ X6))) ◇ ((X7 ◇ X7) ◇ X5)) = (X8 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X9 ◇ X8)) ◇ ((X10 ◇ X10) ◇ X9))) := superpose eq83 eq329 -- forward demodulation 329,83
  have eq356 (X0 X5 X6 X7 : G) : ((X0 ◇ (X5 ◇ (X6 ◇ X6))) ◇ ((X7 ◇ X7) ◇ X5)) = X0 := superpose eq6 eq350 -- forward demodulation 350,6
  have eq357 (X0 X5 X7 : G) : ((X0 ◇ X5) ◇ ((X7 ◇ X7) ◇ X5)) = X0 := superpose eq83 eq356 -- forward demodulation 356,83
  have eq396 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X1 ◇ (X2 ◇ X2))) ◇ ((X5 ◇ X5) ◇ X1))) = X4 := superpose eq9 eq9 -- superposition 9,9
  have eq446 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0)) ◇ (X4 ◇ (X5 ◇ X5)))) ◇ (X6 ◇ (X7 ◇ X7))) ◇ ((X8 ◇ X8) ◇ X6)) = (X4 ◇ X0) := superpose eq9 eq8 -- superposition 8,9
  have eq471 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : (X4 ◇ X0) = ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0)) ◇ (X4 ◇ (X5 ◇ X5)))) ◇ X6) ◇ ((X8 ◇ X8) ◇ X6)) := superpose eq83 eq446 -- forward demodulation 446,83
  have eq502 (X0 X1 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ ((((X3 ◇ X3) ◇ X4) ◇ X1) ◇ ((X5 ◇ X5) ◇ X1))) = X4 := superpose eq83 eq396 -- forward demodulation 396,83
  have eq528 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0)) ◇ (X4 ◇ (X5 ◇ X5)))) = (X4 ◇ X0) := superpose eq357 eq471 -- forward demodulation 471,357
  have eq544 (X0 X3 X4 : G) : ((X0 ◇ X0) ◇ ((X3 ◇ X3) ◇ X4)) = X4 := superpose eq357 eq502 -- forward demodulation 502,357
  have eq557 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X0) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X4)) := superpose eq83 eq528 -- forward demodulation 528,83
  have eq574 (X0 X1 X4 : G) : (X4 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X4)) := superpose eq544 eq557 -- forward demodulation 557,544
  have eq1106 (X0 X1 X2 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X1 := superpose eq357 eq357 -- superposition 357,357
  have eq1289 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X0) = ((X3 ◇ X3) ◇ X0) := superpose eq544 eq544 -- superposition 544,544
  have eq2015 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ X0) ◇ ((X5 ◇ X5) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))))) = X3 := superpose eq1106 eq6 -- superposition 6,1106
  have eq2026 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ X0) ◇ (((X4 ◇ X4) ◇ X1) ◇ X0))) = X3 := superpose eq574 eq2015 -- forward demodulation 2015,574
  have eq2616 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1289 eq95 -- superposition 95,1289
  subsumption eq2616 eq2026

theorem Equation42323216_implies_Equation44446458 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation44446458 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation48217845_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation48217845 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X2 ◇ X3) ◇ X1)) ◇ (X3 ◇ X2))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X1)) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X4 ◇ X5) ◇ X3)) ◇ (X5 ◇ X4)) ◇ X3))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ X4))) ◇ (X2 ◇ X1)) ◇ ((((X5 ◇ X5) ◇ X5) ◇ X0) ◇ (X4 ◇ X3))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ (X0 ◇ (((X2 ◇ X1) ◇ ((X3 ◇ X3) ◇ X3)) ◇ ((X0 ◇ X0) ◇ X0)))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq16 (X0 X1 X2 X3 : G) : ((((X1 ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (X2 ◇ X3))) ◇ (X0 ◇ (X3 ◇ X2))) = X1 := superpose eq10 eq6 -- superposition 6,10
  have eq32 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ (X3 ◇ X1)) ◇ ((X0 ◇ (X5 ◇ X4)) ◇ (((X3 ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ (X4 ◇ X5)))))) = X2 := superpose eq10 eq8 -- superposition 8,10
  have eq85 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((((((X0 ◇ X0) ◇ X0) ◇ X3) ◇ (X4 ◇ X5)) ◇ ((((X3 ◇ X3) ◇ X3) ◇ ((X6 ◇ X7) ◇ (X5 ◇ X4))) ◇ (X7 ◇ X6))) ◇ X1)) ◇ X0)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq197 (X0 X1 X2 : G) : (X2 ◇ X1) = ((((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2))) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2))) ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((X1 ◇ X2) ◇ X0)) := superpose eq16 eq10 -- superposition 10,16
  have eq4081 (X0 X1 X2 X3 X4 : G) : (((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X2 ◇ X1)) ◇ X3) = (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X4 ◇ (X4 ◇ X4))) ◇ (X0 ◇ X4)) := superpose eq6 eq197 -- superposition 197,6
  have eq5171 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X0) = ((((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X3) ◇ X4)) ◇ (X3 ◇ X2)) ◇ X4) := superpose eq4081 eq197 -- superposition 197,4081
  have eq5294 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X4) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X4 ◇ (X4 ◇ X4)))) = ((((((((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X2 ◇ X1)) ◇ X3) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X2 ◇ X1)) ◇ X3)) ◇ ((((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X2 ◇ X1)) ◇ X3) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X2 ◇ X1)) ◇ X3))) ◇ ((((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X2 ◇ X1)) ◇ X3) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X2 ◇ X1)) ◇ X3))) ◇ (X5 ◇ (X5 ◇ X5))) ◇ ((((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X2 ◇ X1)) ◇ X3) ◇ X5)) := superpose eq4081 eq197 -- superposition 197,4081
  have eq5295 (X0 X1 X2 X3 X4 : G) : (X3 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X2 ◇ X1))) = ((X0 ◇ X4) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X4 ◇ (X4 ◇ X4)))) := superpose eq197 eq5294 -- forward demodulation 5294,197
  have eq5405 (X0 X4 : G) : ((X0 ◇ X4) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X4 ◇ (X4 ◇ X4)))) = X0 := superpose eq6 eq5295 -- forward demodulation 5295,6
  have eq5993 (X0 X1 X2 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X1 ◇ X1))) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X0) ◇ (X1 ◇ X0))) = X2 := superpose eq5405 eq6 -- superposition 6,5405
  have eq6701 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = ((X0 ◇ (((X3 ◇ X4) ◇ (((X2 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X2 ◇ X1))) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (X4 ◇ X3)) := superpose eq6 eq5171 -- superposition 5171,6
  have eq6779 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ ((((X3 ◇ X3) ◇ X3) ◇ (X0 ◇ X1)) ◇ ((X5 ◇ X4) ◇ ((((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ (X1 ◇ X0)) ◇ ((X4 ◇ X5) ◇ X2))))) = X3 := superpose eq5171 eq6 -- superposition 6,5171
  have eq10812 (X0 : G) : (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq32 eq6779 -- superposition 6779,32
  have eq11308 (X0 X1 : G) : ((X0 ◇ (X0 ◇ X0)) ◇ ((((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ X0))) = X1 := superpose eq10812 eq6779 -- superposition 6779,10812
  have eq11309 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = ((X0 ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq10812 eq5171 -- superposition 5171,10812
  have eq11313 (X0 X1 : G) : ((X0 ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0))) = X1 := superpose eq10812 eq9 -- superposition 9,10812
  have eq13056 (X0 : G) : (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq197 eq11308 -- superposition 11308,197
  have eq13777 (X0 X1 : G) : ((X0 ◇ (X0 ◇ X0)) ◇ (X1 ◇ (((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((X1 ◇ X1) ◇ X1)))) = X0 := superpose eq13056 eq10 -- superposition 10,13056
  have eq13802 (X0 X1 : G) : (((X0 ◇ X0) ◇ X0) ◇ ((((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0)))) ◇ (X0 ◇ (X0 ◇ X0)))) = X1 := superpose eq13056 eq6 -- superposition 6,13056
  have eq15378 (X0 : G) : ((X0 ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0))) = X0 := superpose eq13056 eq11313 -- superposition 11313,13056
  have eq15379 (X0 X1 : G) : (X1 ◇ X0) = (((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) := superpose eq11313 eq6701 -- superposition 6701,11313
  have eq15407 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((((X0 ◇ X0) ◇ X0) ◇ X0) ◇ (X1 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X1)))) := superpose eq11313 eq10 -- superposition 10,11313
  have eq36216 (X0 : G) : ((X0 ◇ X0) ◇ X0) = (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ (X0 ◇ (X0 ◇ X0)))) := superpose eq10812 eq13802 -- superposition 13802,10812
  have eq37489 (X0 X1 : G) : ((X0 ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0)))) = X1 := superpose eq36216 eq6 -- superposition 6,36216
  have eq41798 (X0 : G) : ((((X0 ◇ X0) ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ (((X0 ◇ X0) ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) = X0 := superpose eq11309 eq37489 -- superposition 37489,11309
  have eq41799 (X0 : G) : ((X0 ◇ X0) ◇ X0) = ((X0 ◇ (X0 ◇ (X0 ◇ X0))) ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq15379 eq37489 -- superposition 37489,15379
  have eq41807 (X0 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq41799 eq41798 -- forward demodulation 41798,41799
  have eq41808 (X0 : G) : (((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq13056 eq41807 -- forward demodulation 41807,13056
  have eq44655 (X0 : G) : ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X0 := superpose eq41808 eq13777 -- superposition 13777,41808
  have eq44657 (X0 : G) : ((X0 ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) = X0 := superpose eq41808 eq15378 -- superposition 15378,41808
  have eq46039 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X1) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) = X1 := superpose eq44655 eq6 -- superposition 6,44655
  have eq47426 (X0 : G) : ((X0 ◇ X0) ◇ X0) = ((((X0 ◇ X0) ◇ X0) ◇ (((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq13056 eq44657 -- superposition 44657,13056
  have eq47513 (X0 : G) : ((X0 ◇ X0) ◇ X0) = ((((X0 ◇ X0) ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq41808 eq47426 -- forward demodulation 47426,41808
  have eq55187 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq47513 eq46039 -- superposition 46039,47513
  have eq56622 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X1)))) = X0 := superpose eq55187 eq10 -- superposition 10,55187
  have eq56652 (X0 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq55187 eq15407 -- superposition 15407,55187
  have eq56686 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq15379 eq56652 -- forward demodulation 56652,15379
  have eq57850 (X0 X1 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0))))) = X1 := superpose eq13056 eq56622 -- superposition 56622,13056
  have eq57872 (X0 X1 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0))) = X1 := superpose eq41808 eq57850 -- forward demodulation 57850,41808
  have eq62709 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = (((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X0)) := superpose eq44655 eq57872 -- superposition 57872,44655
  have eq62722 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = (((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq56686 eq62709 -- forward demodulation 62709,56686
  have eq62725 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq41808 eq62722 -- forward demodulation 62722,41808
  have eq64286 (X0 X1 : G) : ((X1 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ X0)) = X1 := superpose eq62725 eq5405 -- superposition 5405,62725
  have eq64288 (X0 X1 X2 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X1) ◇ (X0 ◇ X1))) = X2 := superpose eq62725 eq5993 -- superposition 5993,62725
  have eq64368 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X0) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X1) ◇ (X0 ◇ X1))) = X2 := superpose eq56686 eq64288 -- forward demodulation 64288,56686
  have eq64370 (X0 X1 : G) : ((X1 ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) = X1 := superpose eq56686 eq64286 -- forward demodulation 64286,56686
  have eq67142 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)))) := superpose eq46039 eq64370 -- superposition 64370,46039
  have eq67209 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := superpose eq64368 eq67142 -- forward demodulation 67142,64368
  have eq69112 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X3 ◇ X4) ◇ (X3 ◇ X4)))) = X2 := superpose eq67209 eq85 -- superposition 85,67209
  have eq69157 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)) = X1 := superpose eq67209 eq41808 -- superposition 41808,67209
  have eq69159 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq67209 eq7 -- superposition 7,67209
  have eq69204 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = ((X1 ◇ (X1 ◇ (X0 ◇ X0))) ◇ (X1 ◇ (X0 ◇ X0))) := superpose eq67209 eq41799 -- superposition 41799,67209
  have eq69224 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq67209 eq62725 -- superposition 62725,67209
  have eq69226 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = X1 := superpose eq67209 eq64370 -- superposition 64370,67209
  have eq69254 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = ((X0 ◇ X0) ◇ X1) := superpose eq69224 eq69204 -- forward demodulation 69204,69224
  have eq69312 (X0 X1 X2 : G) : (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X0 ◇ X0) ◇ X1))) = X2 := superpose eq69224 eq69112 -- forward demodulation 69112,69224
  have eq74618 (X0 X1 X2 : G) : ((((X1 ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X0) ◇ (X2 ◇ (X0 ◇ (X0 ◇ X0)))) = X1 := superpose eq69157 eq16 -- superposition 16,69157
  have eq74668 (X0 X1 X2 : G) : ((((X1 ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X0) ◇ (X2 ◇ X0)) = X1 := superpose eq69224 eq74618 -- forward demodulation 74618,69224
  have eq74679 (X0 X1 X2 : G) : (((X1 ◇ ((X2 ◇ X2) ◇ X2)) ◇ X0) ◇ (X2 ◇ X0)) = X1 := superpose eq69224 eq74668 -- forward demodulation 74668,69224
  have eq83398 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq69254 eq69159 -- superposition 69159,69254
  have eq109934 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X0 ◇ X2) ◇ (X1 ◇ X2)) := superpose eq69226 eq74679 -- superposition 74679,69226
  have eq110197 (X0 : G) : sK0 ≠ (sK1 ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq109934 eq83398 -- superposition 83398,109934
  subsumption eq110197 eq69312

theorem Equation42323216_implies_Equation48217845 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation48217845 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation48272890 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation48272890 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation48273536_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation48273536 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq5 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X1) ◇ X1)) ◇ (X1 ◇ X3))) = X0 := mod_symm (h ..)
  have eq6 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq7 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ X0) ◇ ((X4 ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ ((X2 ◇ X2) ◇ X4)) = (X1 ◇ ((X0 ◇ ((X5 ◇ X1) ◇ X1)) ◇ (X1 ◇ X5))) := superpose eq5 eq5 -- superposition 5,5
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((((((X4 ◇ X4) ◇ X0) ◇ ((X5 ◇ X1) ◇ X1)) ◇ (X1 ◇ X5)) ◇ X1) ◇ X1)) ◇ X0)) = X3 := superpose eq5 eq5 -- superposition 5,5
  have eq47 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X0 ◇ ((X1 ◇ ((X2 ◇ X0) ◇ X0)) ◇ (X0 ◇ X2)))) = X1 := superpose eq7 eq5 -- superposition 5,7
  have eq80 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X0) = ((X3 ◇ X3) ◇ X0) := superpose eq5 eq47 -- superposition 47,5
  have eq108 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ X3) = (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X3) := superpose eq80 eq80 -- superposition 80,80
  have eq167 (X0 X1 : G) : (X1 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) = X1 := superpose eq80 eq5 -- superposition 5,80
  have eq178 (X0 X1 X2 X3 : G) : ((X2 ◇ X1) ◇ X1) = ((X3 ◇ X3) ◇ (X1 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2)))) := superpose eq80 eq47 -- superposition 47,80
  have eq199 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = ((X3 ◇ X3) ◇ (X2 ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X2)) ◇ (X2 ◇ X1)))) := superpose eq80 eq47 -- superposition 47,80
  have eq202 (X0 X4 : G) : (X0 ◇ X0) = (X4 ◇ X4) := superpose eq47 eq199 -- forward demodulation 199,47
  have eq251 (X0 X1 X2 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X2 ◇ X2)) := superpose eq202 eq80 -- superposition 80,202
  have eq252 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq202 eq6 -- superposition 6,202
  have eq285 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq202 eq167 -- superposition 167,202
  have eq301 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) = X0 := superpose eq167 eq47 -- superposition 47,167
  have eq318 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq178 eq301 -- forward demodulation 301,178
  have eq361 (X0 X1 X2 : G) : (X2 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X2))) = X1 := superpose eq285 eq5 -- superposition 5,285
  have eq524 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) = X3 := superpose eq251 eq5 -- superposition 5,251
  have eq559 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X0))) = X3 := superpose eq285 eq524 -- forward demodulation 524,285
  have eq609 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) = X3 := superpose eq285 eq559 -- forward demodulation 559,285
  have eq698 (X0 X2 X3 X4 X5 : G) : (X4 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X5 ◇ X4) ◇ X4)) ◇ (X4 ◇ X5))) = ((X0 ◇ ((X2 ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3))) ◇ ((X3 ◇ X3) ◇ X2)) := superpose eq318 eq7 -- superposition 7,318
  have eq718 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ X0))) = X3 := superpose eq318 eq47 -- superposition 47,318
  have eq719 (X0 X2 X3 : G) : ((X3 ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ X0) = X3 := superpose eq609 eq718 -- forward demodulation 718,609
  have eq734 (X0 X2 X3 X4 X5 : G) : (X4 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X5 ◇ X4) ◇ X4)) ◇ (X4 ◇ X5))) = ((X0 ◇ (X2 ◇ (X3 ◇ X3))) ◇ ((X3 ◇ X3) ◇ X2)) := superpose eq285 eq698 -- forward demodulation 698,285
  have eq746 (X0 X2 X3 : G) : ((X3 ◇ (((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X2))) ◇ X0) = X3 := superpose eq285 eq719 -- forward demodulation 719,285
  have eq754 (X0 X2 X3 X4 X5 : G) : (X4 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X5 ◇ X4) ◇ X4)) ◇ (X4 ◇ X5))) = ((X0 ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) := superpose eq285 eq734 -- forward demodulation 734,285
  have eq758 (X0 X3 : G) : ((X3 ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) = X3 := superpose eq285 eq746 -- forward demodulation 746,285
  have eq764 (X0 X2 X3 : G) : ((X0 ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) = X0 := superpose eq5 eq754 -- forward demodulation 754,5
  have eq837 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X0) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0))))) = X3 := superpose eq609 eq47 -- superposition 47,609
  have eq838 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ (X4 ◇ X4)) ◇ (X4 ◇ X4))) ◇ ((X4 ◇ X4) ◇ X3)) = (((X5 ◇ X5) ◇ X0) ◇ ((X2 ◇ X0) ◇ (((X5 ◇ X5) ◇ X0) ◇ ((X5 ◇ X5) ◇ X0)))) := superpose eq609 eq7 -- superposition 7,609
  have eq875 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ ((((X4 ◇ X4) ◇ X0) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ X0))) = X3 := superpose eq609 eq47 -- superposition 47,609
  have eq876 (X0 X2 X3 X4 : G) : ((X3 ◇ ((((X4 ◇ X4) ◇ X0) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ X0) = X3 := superpose eq609 eq875 -- forward demodulation 875,609
  have eq892 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ (X4 ◇ X4)) ◇ (X4 ◇ X4))) ◇ ((X4 ◇ X4) ◇ X3)) = (((X5 ◇ X5) ◇ X0) ◇ (X2 ◇ X0)) := superpose eq285 eq838 -- forward demodulation 838,285
  have eq893 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X0))) = X3 := superpose eq285 eq837 -- forward demodulation 837,285
  have eq917 (X0 X2 X3 X4 : G) : ((X3 ◇ (((X4 ◇ X4) ◇ X0) ◇ (X2 ◇ X2))) ◇ X0) = X3 := superpose eq285 eq876 -- forward demodulation 876,285
  have eq927 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ ((X4 ◇ X4) ◇ X3)) = (((X5 ◇ X5) ◇ X0) ◇ (X2 ◇ X0)) := superpose eq285 eq892 -- forward demodulation 892,285
  have eq940 (X0 X3 X4 : G) : ((X3 ◇ ((X4 ◇ X4) ◇ X0)) ◇ X0) = X3 := superpose eq285 eq917 -- forward demodulation 917,285
  have eq947 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) = (((X5 ◇ X5) ◇ X0) ◇ (X2 ◇ X0)) := superpose eq285 eq927 -- forward demodulation 927,285
  have eq959 (X0 X1 X2 X5 : G) : ((X1 ◇ X1) ◇ X2) = (((X5 ◇ X5) ◇ X0) ◇ (X2 ◇ X0)) := superpose eq764 eq947 -- forward demodulation 947,764
  have eq1126 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X2 ◇ X2)))) := superpose eq764 eq47 -- superposition 47,764
  have eq1165 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq285 eq1126 -- forward demodulation 1126,285
  have eq1301 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ (X2 ◇ X2))) ◇ X1)) = X4 := superpose eq940 eq9 -- superposition 9,940
  have eq1326 (X0 X1 X2 X3 : G) : (X0 ◇ ((X1 ◇ X1) ◇ X2)) = (X0 ◇ ((X3 ◇ X3) ◇ X2)) := superpose eq940 eq764 -- superposition 764,940
  have eq1341 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) ◇ (X2 ◇ X2)))) = X4 := superpose eq1165 eq1301 -- forward demodulation 1301,1165
  have eq1371 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))))) = X4 := superpose eq285 eq1341 -- forward demodulation 1341,285
  have eq1387 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))))) = X4 := superpose eq285 eq1371 -- forward demodulation 1371,285
  have eq1394 (X0 X1 X3 X4 : G) : (X1 ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ X0) ◇ X1))) = X4 := superpose eq285 eq1387 -- forward demodulation 1387,285
  have eq1477 (X0 X1 X2 : G) : ((X2 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X2 := superpose eq1165 eq940 -- superposition 940,1165
  have eq3108 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ (((((X4 ◇ X4) ◇ X0) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X2) ◇ X2)) ◇ X0))) = X3 := superpose eq361 eq47 -- superposition 47,361
  have eq3121 (X0 X2 X3 X4 : G) : (((X3 ◇ (((((X4 ◇ X4) ◇ X0) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X2) ◇ X2)) ◇ X0) ◇ X2) = X3 := superpose eq1165 eq3108 -- forward demodulation 3108,1165
  have eq3190 (X0 X2 X3 X4 : G) : (((X3 ◇ (((X4 ◇ X4) ◇ X0) ◇ X2)) ◇ X0) ◇ X2) = X3 := superpose eq758 eq3121 -- forward demodulation 3121,758
  have eq5342 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq959 eq252 -- superposition 252,959
  have eq7707 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ ((X2 ◇ X2) ◇ X3))) = ((X0 ◇ X3) ◇ X1) := superpose eq1477 eq3190 -- superposition 3190,1477
  have eq8195 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X0) = (X1 ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ X4)))) := superpose eq893 eq1326 -- superposition 1326,893
  have eq8869 (X0 X1 X3 X4 : G) : (X1 ◇ X0) = (X1 ◇ ((X0 ◇ X4) ◇ ((X3 ◇ X3) ◇ X4))) := superpose eq1165 eq8195 -- forward demodulation 8195,1165
  have eq9150 (X0 X1 X4 : G) : (X1 ◇ X0) = ((X1 ◇ X4) ◇ (X0 ◇ X4)) := superpose eq7707 eq8869 -- forward demodulation 8869,7707
  have eq9477 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (sK0 ◇ (X1 ◇ X1))) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq108 eq5342 -- superposition 5342,108
  have eq9525 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ (sK0 ◇ (X1 ◇ X1))) ◇ ((X3 ◇ X3) ◇ sK1))) := superpose eq9150 eq9477 -- forward demodulation 9477,9150
  have eq9600 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq1394 eq9525 -- forward demodulation 9525,1394
  subsumption eq9600 eq285

theorem Equation42323216_implies_Equation48273536 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation48273536 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation44390541_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation44390541
#print axioms HNAllLaws.Equation44410811_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation44410811
#print axioms HNAllLaws.Equation44445959_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation44445959
#print axioms HNAllLaws.Equation44446330_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation44446330
#print axioms HNAllLaws.Equation44446361_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation44446361
#print axioms HNAllLaws.Equation44446423_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation44446423
#print axioms HNAllLaws.Equation44446458_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation44446458
#print axioms HNAllLaws.Equation48217845_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation48217845
#print axioms HNAllLaws.Equation42323216_implies_Equation48272890
#print axioms HNAllLaws.Equation48273536_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation48273536
