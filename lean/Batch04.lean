import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation67957244_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation67957244 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X1) ◇ (((X3 ◇ X3) ◇ X2) ◇ X1)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ X2) = (((X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2))) ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)))) ◇ (X4 ◇ (X0 ◇ (((X5 ◇ X5) ◇ X4) ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2))))))) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ X3))) ◇ ((X5 ◇ X1) ◇ (X0 ◇ X1)))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ ((X0 ◇ (X2 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X1) ◇ (X2 ◇ X2)))) ◇ (X1 ◇ ((X0 ◇ (X2 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X1) ◇ (X2 ◇ X2))))) ◇ ((X2 ◇ X2) ◇ ((X4 ◇ (X1 ◇ ((X0 ◇ (X2 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X1) ◇ (X2 ◇ X2))))) ◇ X0))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ (((X6 ◇ X6) ◇ X2) ◇ (X4 ◇ ((X0 ◇ X3) ◇ (((X5 ◇ X5) ◇ X4) ◇ X3)))))) ◇ ((X7 ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)))) = X7 := superpose eq6 eq9 -- superposition 9,6
  have eq17 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X2 ◇ X2) = (((X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2))) ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)))) ◇ ((X4 ◇ ((X5 ◇ X6) ◇ (((X7 ◇ X7) ◇ X4) ◇ X6))) ◇ (X0 ◇ (X5 ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2))))))) := superpose eq6 eq9 -- superposition 9,6
  have eq19 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2))) ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)))) ◇ ((X4 ◇ (((X2 ◇ X2) ◇ X5) ◇ (((X6 ◇ X6) ◇ X4) ◇ X5))) ◇ ((X7 ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)))) ◇ X0))) = X7 := superpose eq6 eq9 -- superposition 9,6
  have eq22 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ ((X3 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X4))) ◇ ((X0 ◇ X6) ◇ (X3 ◇ X6))) ◇ ((X7 ◇ X1) ◇ (X0 ◇ X1)))) = X7 := superpose eq9 eq6 -- superposition 6,9
  have eq35 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = (((X2 ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (((X3 ◇ X3) ◇ X2) ◇ (X1 ◇ X1)))) ◇ (X2 ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (((X3 ◇ X3) ◇ X2) ◇ (X1 ◇ X1))))) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq6 eq8 -- superposition 8,6
  have eq36 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0))) = (((X0 ◇ ((((((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0))) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0))) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0))))) ◇ (X0 ◇ ((((((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0))) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0))) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0)))))) ◇ ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) ◇ (X0 ◇ X0))) := superpose eq8 eq8 -- superposition 8,8
  have eq125 (X0 X1 X2 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ ((X5 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1)))) = X5 := superpose eq6 eq11 -- superposition 11,6
  have eq228 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X4) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X4))) ◇ ((X5 ◇ X1) ◇ (X0 ◇ X1)))) = X5 := superpose eq125 eq6 -- superposition 6,125
  have eq381 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) = X2 := superpose eq125 eq228 -- superposition 228,125
  have eq608 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X3) ◇ ((X2 ◇ X2) ◇ X3))) ◇ ((X4 ◇ X1) ◇ (X0 ◇ X1)))) = X4 := superpose eq381 eq6 -- superposition 6,381
  have eq784 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ (X4 ◇ ((X0 ◇ X2) ◇ (((X5 ◇ X5) ◇ X4) ◇ X2)))) ◇ X0)) ◇ ((X6 ◇ X1) ◇ (X3 ◇ X1)))) = X6 := superpose eq6 eq608 -- superposition 608,6
  have eq1379 (X0 X1 X2 X5 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0)) ◇ ((X5 ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)))) = X5 := superpose eq6 eq784 -- superposition 784,6
  have eq1603 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ X1) = (((X2 ◇ ((X0 ◇ X1) ◇ (((X3 ◇ X3) ◇ X2) ◇ X1))) ◇ (X2 ◇ ((X0 ◇ X1) ◇ (((X3 ◇ X3) ◇ X2) ◇ X1)))) ◇ ((X4 ◇ (((X1 ◇ X1) ◇ X5) ◇ (((X6 ◇ X6) ◇ X4) ◇ X5))) ◇ (X0 ◇ X0))) := superpose eq6 eq17 -- superposition 17,6
  have eq1682 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) = X2 := superpose eq1379 eq1379 -- superposition 1379,1379
  have eq2068 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X1 ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1))))) = X1 := superpose eq10 eq1682 -- superposition 1682,10
  have eq2476 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ X0) = (((X1 ◇ ((X0 ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ X0)))) ◇ (X1 ◇ ((X0 ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ X0))))) ◇ ((X3 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X4) ◇ (((X5 ◇ X5) ◇ X3) ◇ X4))) ◇ (X0 ◇ X0))) := superpose eq2068 eq19 -- superposition 19,2068
  have eq2497 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq1603 eq2476 -- forward demodulation 2476,1603
  have eq2712 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) = X2 := superpose eq2497 eq1379 -- superposition 1379,2497
  have eq2713 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) = X1 := superpose eq2497 eq1682 -- superposition 1682,2497
  have eq3811 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) := superpose eq2712 eq35 -- superposition 35,2712
  have eq3814 (X0 X1 : G) : (X1 ◇ X1) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) := superpose eq2712 eq6 -- superposition 6,2712
  have eq3835 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq2497 eq3814 -- forward demodulation 3814,2497
  have eq3837 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) := superpose eq2497 eq3811 -- forward demodulation 3811,2497
  have eq3846 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq3835 eq3837 -- forward demodulation 3837,3835
  have eq3848 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq3835 eq3846 -- forward demodulation 3846,3835
  have eq4379 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) := superpose eq3848 eq6 -- superposition 6,3848
  have eq4400 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) := superpose eq3848 eq1682 -- superposition 1682,3848
  have eq4428 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq3848 eq7 -- superposition 7,3848
  have eq4582 (X1 X2 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X2)) := superpose eq3835 eq4400 -- forward demodulation 4400,3835
  have eq5744 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X1)) = ((X2 ◇ X2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X2))) := superpose eq4582 eq6 -- superposition 6,4582
  have eq5827 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq3835 eq5744 -- forward demodulation 5744,3835
  have eq6312 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)))) = X3 := superpose eq5827 eq1682 -- superposition 1682,5827
  have eq6469 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)))) = X3 := superpose eq3835 eq6312 -- forward demodulation 6312,3835
  have eq7129 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ ((X4 ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)))) = X4 := superpose eq4379 eq2712 -- superposition 2712,4379
  have eq7134 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)))) = X1 := superpose eq4379 eq2713 -- superposition 2713,4379
  have eq7150 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (sK0 ◇ (X1 ◇ X1))) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq4379 eq4428 -- superposition 4428,4379
  have eq7489 (X1 X2 : G) : (X1 ◇ (X2 ◇ X2)) = X1 := superpose eq6469 eq7134 -- forward demodulation 7134,6469
  have eq7494 (X0 X1 X3 X4 : G) : ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X4 ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)))) = X4 := superpose eq3835 eq7129 -- forward demodulation 7129,3835
  have eq7620 (X0 X1 X3 X4 : G) : ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X4 ◇ (X3 ◇ X3)))) = X4 := superpose eq7489 eq7494 -- forward demodulation 7494,7489
  have eq7655 (X0 X1 X3 X4 : G) : ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X4)) = X4 := superpose eq7489 eq7620 -- forward demodulation 7620,7489
  have eq7673 (X0 X3 X4 : G) : ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X4)) = X4 := superpose eq3835 eq7655 -- forward demodulation 7655,3835
  have eq7960 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq2068 eq7150 -- superposition 7150,2068
  have eq8992 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)))) = X1 := superpose eq7489 eq608 -- superposition 608,7489
  have eq9000 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ ((X3 ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X1)))) = X3 := superpose eq7489 eq6 -- superposition 6,7489
  have eq9080 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ (X3 ◇ ((X0 ◇ X0) ◇ X1)))) = X3 := superpose eq7489 eq9000 -- forward demodulation 9000,7489
  have eq9087 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = X1 := superpose eq7673 eq8992 -- forward demodulation 8992,7673
  have eq9131 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X1 ◇ (X3 ◇ ((X0 ◇ X0) ◇ X1)))) = X3 := superpose eq3835 eq9080 -- forward demodulation 9080,3835
  have eq10341 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0))) = X3 := superpose eq7673 eq1682 -- superposition 1682,7673
  have eq10431 (X0 X1 X3 : G) : ((X3 ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0) = X3 := superpose eq7673 eq10341 -- forward demodulation 10341,7673
  have eq14049 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq9087 eq9131 -- superposition 9131,9087
  have eq14464 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X3 ◇ X3) ◇ (((((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ X5) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0))) ◇ X5))) ◇ ((X6 ◇ X7) ◇ (X4 ◇ X7))) ◇ ((X8 ◇ X3) ◇ (X6 ◇ X3)))) = X8 := superpose eq36 eq22 -- superposition 22,36
  have eq14597 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X8 ◇ X3) ◇ (X6 ◇ X3)) ◇ ((((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ X5) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0))) ◇ X5))) ◇ ((X6 ◇ X7) ◇ (X4 ◇ X7)))) = X8 := superpose eq14049 eq14464 -- forward demodulation 14464,14049
  have eq14598 (X0 X1 X2 X3 X4 X6 X7 X8 : G) : (((X8 ◇ X3) ◇ (X6 ◇ X3)) ◇ ((((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) ◇ (X0 ◇ X0)) ◇ X4) ◇ ((X6 ◇ X7) ◇ (X4 ◇ X7)))) = X8 := superpose eq9087 eq14597 -- forward demodulation 14597,9087
  have eq14599 (X0 X1 X2 X3 X4 X6 X7 X8 : G) : (((X8 ◇ X3) ◇ (X6 ◇ X3)) ◇ (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) ◇ X4) ◇ ((X6 ◇ X7) ◇ (X4 ◇ X7)))) = X8 := superpose eq7489 eq14598 -- forward demodulation 14598,7489
  have eq14600 (X1 X3 X4 X6 X7 X8 : G) : (((X8 ◇ X3) ◇ (X6 ◇ X3)) ◇ (((X1 ◇ X1) ◇ X4) ◇ ((X6 ◇ X7) ◇ (X4 ◇ X7)))) = X8 := superpose eq10431 eq14599 -- forward demodulation 14599,10431
  have eq15189 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = (X0 ◇ ((X2 ◇ X4) ◇ ((X3 ◇ X3) ◇ X4))) := superpose eq14600 eq10431 -- superposition 10431,14600
  have eq15193 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq9087 eq15189 -- forward demodulation 15189,9087
  have eq15399 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X3))) = ((X1 ◇ X3) ◇ X0) := superpose eq10431 eq15193 -- superposition 15193,10431
  have eq15426 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq15193 eq7960 -- superposition 7960,15193
  have eq15733 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ ((X0 ◇ X0) ◇ (sK1 ◇ (X1 ◇ X1))))) := superpose eq4379 eq15426 -- superposition 15426,4379
  have eq15735 (X1 X2 : G) : sK0 ≠ ((sK1 ◇ (sK1 ◇ (X1 ◇ X1))) ◇ ((X2 ◇ X2) ◇ sK0)) := superpose eq15399 eq15733 -- forward demodulation 15733,15399
  have eq15751 (X2 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X2 ◇ X2) ◇ sK0)) := superpose eq7489 eq15735 -- forward demodulation 15735,7489
  subsumption eq15751 eq7673

theorem Equation42323216_implies_Equation67957244 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation67957244 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation67957681_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation67957681 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2) ◇ (X4 ◇ ((X0 ◇ X5) ◇ (((X0 ◇ X0) ◇ X4) ◇ X5))))))) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3))) ◇ ((X4 ◇ X5) ◇ (X0 ◇ X5)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X2 ◇ (X3 ◇ ((X0 ◇ X4) ◇ (((X0 ◇ X0) ◇ X3) ◇ X4)))) ◇ X0))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2) ◇ (X4 ◇ ((X0 ◇ X5) ◇ (((X0 ◇ X0) ◇ X4) ◇ X5)))))) ◇ ((X6 ◇ X7) ◇ ((X3 ◇ X3) ◇ X7)))) = X6 := superpose eq6 eq9 -- superposition 9,6
  have eq15 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X2 ◇ (X3 ◇ ((X0 ◇ X4) ◇ (((X0 ◇ X0) ◇ X3) ◇ X4)))) ◇ X0)) ◇ ((X5 ◇ X6) ◇ (X2 ◇ X6)))) = X5 := superpose eq6 eq9 -- superposition 9,6
  have eq18 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X5 ◇ X5) = ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ X4) ◇ (((X3 ◇ X3) ◇ X2) ◇ X4))) ◇ (X0 ◇ (X3 ◇ (X6 ◇ ((X0 ◇ X7) ◇ (((X0 ◇ X0) ◇ X6) ◇ X7))))))) := superpose eq6 eq9 -- superposition 9,6
  have eq22 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X5) ◇ (((X0 ◇ X0) ◇ X3) ◇ X5)) = ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ X4) ◇ (((X3 ◇ X3) ◇ X2) ◇ X4))) ◇ X0)) := superpose eq6 eq9 -- superposition 9,6
  have eq23 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ X7) ◇ (X4 ◇ X7)) = ((X1 ◇ X1) ◇ ((X2 ◇ (((X3 ◇ ((X4 ◇ X5) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5))) ◇ X6) ◇ ((((X3 ◇ ((X4 ◇ X5) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5))) ◇ (X3 ◇ ((X4 ◇ X5) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5)))) ◇ X2) ◇ X6))) ◇ X0)) := superpose eq9 eq9 -- superposition 9,9
  have eq38 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0))) := superpose eq6 eq10 -- superposition 10,6
  have eq55 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ (X0 ◇ X0)) := superpose eq38 eq38 -- superposition 38,38
  have eq87 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ ((X3 ◇ (X4 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3) ◇ (X5 ◇ ((X4 ◇ X6) ◇ (((X4 ◇ X4) ◇ X5) ◇ X6)))))) ◇ (X7 ◇ ((X0 ◇ X0) ◇ (X8 ◇ ((X7 ◇ X9) ◇ (((X7 ◇ X7) ◇ X8) ◇ X9))))))) := superpose eq8 eq8 -- superposition 8,8
  have eq122 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ ((X3 ◇ (X4 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3) ◇ (X5 ◇ ((X4 ◇ X6) ◇ (((X4 ◇ X4) ◇ X5) ◇ X6)))))) ◇ (X7 ◇ X7))) := superpose eq6 eq87 -- forward demodulation 87,6
  have eq179 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq55 eq38 -- superposition 38,55
  have eq184 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ X4) ◇ (((X3 ◇ X3) ◇ X2) ◇ X4))) ◇ (X0 ◇ X0))) = X3 := superpose eq55 eq9 -- superposition 9,55
  have eq323 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq179 eq7 -- superposition 7,179
  have eq679 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X6 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ (X7 ◇ ((X6 ◇ X8) ◇ (((X6 ◇ X6) ◇ X7) ◇ X8))))) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X2 ◇ (X3 ◇ ((X4 ◇ X5) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5)))) ◇ X4)) ◇ (X0 ◇ X0))) := superpose eq8 eq15 -- superposition 15,8
  have eq685 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X2 ◇ (X3 ◇ ((X4 ◇ X5) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5)))) ◇ X4)) ◇ (X0 ◇ X0))) = X2 := superpose eq179 eq15 -- superposition 15,179
  have eq712 (X0 X2 X6 X7 X8 : G) : (X6 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ (X7 ◇ ((X6 ◇ X8) ◇ (((X6 ◇ X6) ◇ X7) ◇ X8))))) = X2 := superpose eq685 eq679 -- forward demodulation 679,685
  have eq1762 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X7 ◇ (X4 ◇ (X8 ◇ ((X7 ◇ X9) ◇ (((X7 ◇ X7) ◇ X8) ◇ X9))))) = ((X1 ◇ X1) ◇ ((X2 ◇ (((X3 ◇ ((X4 ◇ X5) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5))) ◇ X6) ◇ ((((X3 ◇ ((X4 ◇ X5) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5))) ◇ (X3 ◇ ((X4 ◇ X5) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5)))) ◇ X2) ◇ X6))) ◇ (X0 ◇ X0))) := superpose eq18 eq9 -- superposition 9,18
  have eq1794 (X3 X4 X5 X7 X8 X9 : G) : (X3 ◇ ((X4 ◇ X5) ◇ (((X4 ◇ X4) ◇ X3) ◇ X5))) = (X7 ◇ (X4 ◇ (X8 ◇ ((X7 ◇ X9) ◇ (((X7 ◇ X7) ◇ X8) ◇ X9))))) := superpose eq184 eq1762 -- forward demodulation 1762,184
  have eq3239 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((X9 ◇ X9) ◇ ((X10 ◇ ((X8 ◇ X11) ◇ (((X8 ◇ X8) ◇ X10) ◇ X11))) ◇ (X1 ◇ X1))) = (X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X8) ◇ ((X2 ◇ (X3 ◇ ((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X2) ◇ (X5 ◇ ((X3 ◇ X6) ◇ (((X3 ◇ X3) ◇ X5) ◇ X6)))))) ◇ ((X0 ◇ X7) ◇ ((X4 ◇ X4) ◇ X7))))) := superpose eq11 eq22 -- superposition 22,11
  have eq3268 (X0 X1 X2 X4 X7 X8 X9 X10 X11 : G) : ((X9 ◇ X9) ◇ ((X10 ◇ ((X8 ◇ X11) ◇ (((X8 ◇ X8) ◇ X10) ◇ X11))) ◇ (X1 ◇ X1))) = (X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X8) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X7) ◇ ((X4 ◇ X4) ◇ X7))))) := superpose eq712 eq3239 -- forward demodulation 3239,712
  have eq3426 (X0 X1 X2 X4 X7 X8 : G) : (X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X8) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X7) ◇ ((X4 ◇ X4) ◇ X7))))) = X8 := superpose eq184 eq3268 -- forward demodulation 3268,184
  have eq37256 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = ((X0 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq23 eq23 -- superposition 23,23
  have eq44967 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ X1) ◇ (((X0 ◇ X0) ◇ sK1) ◇ X1))) := superpose eq37256 eq323 -- superposition 323,37256
  have eq45392 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) ◇ (((X0 ◇ X0) ◇ sK1) ◇ (X2 ◇ sK0)))) := superpose eq37256 eq44967 -- superposition 44967,37256
  have eq45874 (X0 X1 X2 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ ((X2 ◇ (X3 ◇ ((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X2) ◇ (X5 ◇ ((X3 ◇ X6) ◇ (((X3 ◇ X3) ◇ X5) ◇ X6)))))) ◇ sK0)))) := superpose eq122 eq45392 -- superposition 45392,122
  have eq45905 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ ((X2 ◇ X2) ◇ sK0)))) := superpose eq712 eq45874 -- forward demodulation 45874,712
  have eq45952 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ X1) ◇ (((X2 ◇ X2) ◇ sK1) ◇ X1))) := superpose eq37256 eq45905 -- superposition 45905,37256
  have eq46005 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ ((X2 ◇ X2) ◇ sK1)) ◇ (X0 ◇ X0))) := superpose eq179 eq45952 -- superposition 45952,179
  have eq49600 (X0 X1 X2 X3 : G) : sK0 ≠ (X0 ◇ (((X1 ◇ X1) ◇ sK0) ◇ (X2 ◇ ((X0 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3))))) := superpose eq1794 eq46005 -- superposition 46005,1794
  have eq50613 : sK0 ≠ sK0 := superpose eq3426 eq49600 -- superposition 49600,3426
  subsumption eq50613 rfl

theorem Equation42323216_implies_Equation67957681 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation67957681 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation67957848_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation67957848 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X4 ◇ ((X0 ◇ X5) ◇ (((X3 ◇ X3) ◇ X4) ◇ X5))))))) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) ◇ ((X4 ◇ X5) ◇ (X0 ◇ X5)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ (X3 ◇ ((X0 ◇ X4) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X3) ◇ X4)))) ◇ X0))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq14 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ ((X3 ◇ X4) ◇ (((X1 ◇ X1) ◇ X2) ◇ X4))) ◇ ((X0 ◇ X5) ◇ (X3 ◇ X5))) ◇ ((X6 ◇ X7) ◇ (X0 ◇ X7))) ◇ ((X8 ◇ X9) ◇ (X6 ◇ X9)))) = X8 := superpose eq9 eq9 -- superposition 9,9
  have eq40 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq6 eq8 -- superposition 8,6
  have eq61 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq40 eq6 -- superposition 6,40
  have eq68 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq40 eq61 -- forward demodulation 61,40
  have eq90 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ (X3 ◇ ((X4 ◇ X5) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X3) ◇ X5)))) ◇ X4))) ◇ X0))) = X2 := superpose eq10 eq6 -- superposition 6,10
  have eq107 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ (X3 ◇ ((X4 ◇ X5) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X3) ◇ X5)))) ◇ X4))) ◇ X0))) = X2 := superpose eq68 eq90 -- forward demodulation 90,68
  have eq125 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ ((X1 ◇ X1) ◇ ((X0 ◇ (X3 ◇ ((X4 ◇ X5) ◇ (((X1 ◇ X1) ◇ X3) ◇ X5)))) ◇ X4))) ◇ X0))) = X2 := superpose eq68 eq107 -- forward demodulation 107,68
  have eq153 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)))) = X1 := superpose eq68 eq6 -- superposition 6,68
  have eq158 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) ◇ (X0 ◇ X0))) = X0 := superpose eq68 eq9 -- superposition 9,68
  have eq1942 (X0 X1 X2 : G) : (X1 ◇ ((X0 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2))) = ((X0 ◇ X0) ◇ X0) := superpose eq158 eq125 -- superposition 125,158
  have eq2588 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = (((X0 ◇ X1) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X1)) ◇ X0) := superpose eq158 eq1942 -- superposition 1942,158
  have eq2631 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq1942 eq6 -- superposition 6,1942
  have eq2695 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = (((X0 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1)) ◇ X0) := superpose eq68 eq2588 -- forward demodulation 2588,68
  have eq2745 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X0) := superpose eq68 eq2695 -- forward demodulation 2695,68
  have eq2770 (X0 X1 : G) : (X0 ◇ X0) = (((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X0) := superpose eq68 eq2745 -- forward demodulation 2745,68
  have eq4156 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((((X2 ◇ ((X3 ◇ X4) ◇ (((X1 ◇ X1) ◇ X2) ◇ X4))) ◇ ((X5 ◇ X6) ◇ (X3 ◇ X6))) ◇ ((X7 ◇ X8) ◇ (X5 ◇ X8))) ◇ ((X0 ◇ X9) ◇ (X7 ◇ X9))))) ◇ (X1 ◇ X1)) := superpose eq14 eq2770 -- superposition 2770,14
  have eq4256 (X0 X1 X2 : G) : ((X0 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)))) := superpose eq2770 eq153 -- superposition 153,2770
  have eq4275 (X0 X2 : G) : ((X0 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = X0 := superpose eq153 eq4256 -- forward demodulation 4256,153
  have eq4304 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X1 ◇ X1) = ((X0 ◇ ((X1 ◇ X1) ◇ ((((X2 ◇ ((X3 ◇ X4) ◇ (((X1 ◇ X1) ◇ X2) ◇ X4))) ◇ ((X5 ◇ X6) ◇ (X3 ◇ X6))) ◇ ((X7 ◇ X8) ◇ (X5 ◇ X8))) ◇ ((X0 ◇ X9) ◇ (X7 ◇ X9))))) ◇ (X1 ◇ X1)) := superpose eq68 eq4156 -- forward demodulation 4156,68
  have eq4342 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq14 eq4304 -- forward demodulation 4304,14
  have eq4989 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ X1) = (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ ((X3 ◇ X4) ◇ (((X1 ◇ X1) ◇ X2) ◇ X4))) ◇ ((X0 ◇ X5) ◇ (X3 ◇ X5))))) := superpose eq9 eq4275 -- superposition 4275,9
  have eq5147 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ X1) = (X0 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ X4) ◇ (((X1 ◇ X1) ◇ X2) ◇ X4))) ◇ ((X0 ◇ X5) ◇ (X3 ◇ X5))))) := superpose eq4342 eq4989 -- forward demodulation 4989,4342
  have eq5165 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq9 eq5147 -- forward demodulation 5147,9
  have eq5547 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq5165 eq7 -- superposition 7,5165
  have eq5589 (X0 X1 X2 X3 : G) : (X1 ◇ ((X2 ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ X3))) = ((X0 ◇ X0) ◇ X2) := superpose eq5165 eq1942 -- superposition 1942,5165
  have eq5590 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq5165 eq2631 -- superposition 2631,5165
  have eq5614 (X0 : G) : sK0 ≠ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq5589 eq5547 -- forward demodulation 5547,5589
  subsumption eq5614 eq5590

theorem Equation42323216_implies_Equation67957848 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation67957848 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation67958015_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation67958015 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X3) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ (X4 ◇ ((X0 ◇ X5) ◇ (((X4 ◇ X4) ◇ X4) ◇ X5))))))) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ X3) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ ((X4 ◇ X5) ◇ (X0 ◇ X5)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 : G) : ((X0 ◇ X3) ◇ (((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X3)) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ (X4 ◇ ((X0 ◇ X5) ◇ (((X4 ◇ X4) ◇ X4) ◇ X5)))))) ◇ ((X6 ◇ X7) ◇ ((X3 ◇ X3) ◇ X7)))) = X6 := superpose eq6 eq9 -- superposition 9,6
  have eq14 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ ((X3 ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4))) ◇ ((X0 ◇ X5) ◇ (X3 ◇ X5))) ◇ ((X6 ◇ X7) ◇ (X0 ◇ X7))) ◇ ((X8 ◇ X9) ◇ (X6 ◇ X9)))) = X8 := superpose eq9 eq9 -- superposition 9,9
  have eq18 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4))) ◇ ((X5 ◇ (X6 ◇ ((X0 ◇ X7) ◇ (((X6 ◇ X6) ◇ X6) ◇ X7)))) ◇ X0))) = X5 := superpose eq6 eq9 -- superposition 9,6
  have eq20 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X5) ◇ (((X3 ◇ X3) ◇ X3) ◇ X5)) = ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4))) ◇ X0)) := superpose eq6 eq9 -- superposition 9,6
  have eq29 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ ((X3 ◇ (X4 ◇ (((X3 ◇ X3) ◇ X3) ◇ (X5 ◇ ((X4 ◇ X6) ◇ (((X5 ◇ X5) ◇ X5) ◇ X6)))))) ◇ (X7 ◇ ((X0 ◇ X0) ◇ (X8 ◇ ((X7 ◇ X9) ◇ (((X8 ◇ X8) ◇ X8) ◇ X9))))))) := superpose eq8 eq8 -- superposition 8,8
  have eq39 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ (X3 ◇ (((X0 ◇ X4) ◇ (((((X5 ◇ X5) ◇ X5) ◇ ((X5 ◇ X5) ◇ X5)) ◇ ((X5 ◇ X5) ◇ X5)) ◇ X4)) ◇ (((X3 ◇ X3) ◇ X3) ◇ (X5 ◇ X0))))) := superpose eq6 eq8 -- superposition 8,6
  have eq42 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq8 eq8 -- superposition 8,8
  have eq44 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X5 ◇ X5) ◇ (X6 ◇ ((X7 ◇ ((X6 ◇ X6) ◇ X6)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ (((X1 ◇ X1) ◇ X1) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4)))))))))) = X7 := superpose eq8 eq6 -- superposition 6,8
  have eq46 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X6 ◇ X6) ◇ X6) = ((X5 ◇ X5) ◇ (X6 ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ (((X1 ◇ X1) ◇ X1) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4))))))))) := superpose eq8 eq6 -- superposition 6,8
  have eq48 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ (((X1 ◇ X1) ◇ X1) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4))))))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ (((X1 ◇ X1) ◇ X1) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4))))))) ◇ sK1) ◇ sK2))) := superpose eq8 eq7 -- superposition 7,8
  have eq66 (X1 X2 X3 X4 X5 X6 X7 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ ((X3 ◇ (X4 ◇ (((X3 ◇ X3) ◇ X3) ◇ (X5 ◇ ((X4 ◇ X6) ◇ (((X5 ◇ X5) ◇ X5) ◇ X6)))))) ◇ (X7 ◇ X7))) := superpose eq6 eq29 -- forward demodulation 29,6
  have eq84 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq48 -- superposition 48,8
  have eq103 (X0 X1 X2 X4 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X2)) = ((X4 ◇ X4) ◇ (X1 ◇ X2)) := superpose eq10 eq10 -- superposition 10,10
  have eq131 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2)))) = X2 := superpose eq10 eq6 -- superposition 6,10
  have eq151 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ X3) ◇ ((((((X4 ◇ ((X2 ◇ X5) ◇ (((X4 ◇ X4) ◇ X4) ◇ X5))) ◇ (X4 ◇ ((X2 ◇ X5) ◇ (((X4 ◇ X4) ◇ X4) ◇ X5)))) ◇ (X4 ◇ ((X2 ◇ X5) ◇ (((X4 ◇ X4) ◇ X4) ◇ X5)))) ◇ (((X4 ◇ ((X2 ◇ X5) ◇ (((X4 ◇ X4) ◇ X4) ◇ X5))) ◇ (X4 ◇ ((X2 ◇ X5) ◇ (((X4 ◇ X4) ◇ X4) ◇ X5)))) ◇ (X4 ◇ ((X2 ◇ X5) ◇ (((X4 ◇ X4) ◇ X4) ◇ X5))))) ◇ (((X4 ◇ ((X2 ◇ X5) ◇ (((X4 ◇ X4) ◇ X4) ◇ X5))) ◇ (X4 ◇ ((X2 ◇ X5) ◇ (((X4 ◇ X4) ◇ X4) ◇ X5)))) ◇ (X4 ◇ ((X2 ◇ X5) ◇ (((X4 ◇ X4) ◇ X4) ◇ X5))))) ◇ X3)) = X0 := superpose eq10 eq9 -- superposition 9,10
  have eq177 (X0 X1 X2 X3 : G) : ((((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ X3) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)) = X0 := superpose eq6 eq151 -- forward demodulation 151,6
  have eq235 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4))) ◇ (X0 ◇ X0))) = X3 := superpose eq42 eq9 -- superposition 9,42
  have eq534 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ X2) = ((X3 ◇ X3) ◇ ((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X4 ◇ X4)) ◇ ((X5 ◇ X5) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2))))) := superpose eq103 eq131 -- superposition 131,103
  have eq542 (X0 X1 X2 X4 X5 X6 : G) : (X4 ◇ (((X2 ◇ X2) ◇ X2) ◇ (X5 ◇ ((X4 ◇ X6) ◇ (((X5 ◇ X5) ◇ X5) ◇ X6))))) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0))) := superpose eq8 eq131 -- superposition 131,8
  have eq548 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0))) = X2 := superpose eq42 eq131 -- superposition 131,42
  have eq588 (X2 X4 X5 X6 : G) : (X4 ◇ (((X2 ◇ X2) ◇ X2) ◇ (X5 ◇ ((X4 ◇ X6) ◇ (((X5 ◇ X5) ◇ X5) ◇ X6))))) = X2 := superpose eq548 eq542 -- forward demodulation 542,548
  have eq662 (X0 X1 X3 : G) : (((X0 ◇ X0) ◇ X3) ◇ (((X1 ◇ X1) ◇ X1) ◇ X3)) = X1 := superpose eq42 eq177 -- superposition 177,42
  have eq672 (X0 X1 X2 X3 : G) : (((X0 ◇ X1) ◇ (((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X1)) ◇ (((X3 ◇ X3) ◇ X3) ◇ (X2 ◇ X0))) = X3 := superpose eq10 eq177 -- superposition 177,10
  have eq1142 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ ((sK1 ◇ X2) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2))) ◇ ((sK1 ◇ sK1) ◇ sK0)))) := superpose eq20 eq84 -- superposition 84,20
  have eq1445 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ X0) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ X0))) := superpose eq20 eq1142 -- superposition 1142,20
  have eq1937 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ ((X1 ◇ ((X2 ◇ X3) ◇ (((X1 ◇ X1) ◇ X1) ◇ X3))) ◇ (sK1 ◇ sK1))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (((X2 ◇ X2) ◇ X2) ◇ sK0)))) := superpose eq20 eq1445 -- superposition 1445,20
  have eq1964 (X2 : G) : sK0 ≠ (sK1 ◇ (X2 ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (((X2 ◇ X2) ◇ X2) ◇ sK0)))) := superpose eq235 eq1937 -- forward demodulation 1937,235
  have eq4147 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X1 ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (((X0 ◇ X0) ◇ X1) ◇ sK0)))) := superpose eq42 eq1964 -- superposition 1964,42
  have eq8350 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X7 ◇ X7) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ ((X8 ◇ X8) ◇ ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ (((X3 ◇ X3) ◇ X3) ◇ (X5 ◇ ((X4 ◇ X6) ◇ (((X5 ◇ X5) ◇ X5) ◇ X6)))))))))))) = X1 := superpose eq46 eq131 -- superposition 131,46
  have eq8805 (X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ (((X3 ◇ X3) ◇ X3) ◇ (X5 ◇ ((X4 ◇ X6) ◇ (((X5 ◇ X5) ◇ X5) ◇ X6)))))))) = X1 := superpose eq534 eq8350 -- forward demodulation 8350,534
  have eq9185 (X1 X2 X3 : G) : (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) = X1 := superpose eq588 eq8805 -- forward demodulation 8805,588
  have eq12993 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ ((X3 ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4))) ◇ ((X5 ◇ X6) ◇ (X3 ◇ X6))) ◇ (((X7 ◇ X7) ◇ X8) ◇ (X5 ◇ X8))) ◇ ((X9 ◇ ((X10 ◇ (X11 ◇ (((X10 ◇ X10) ◇ X10) ◇ (X12 ◇ ((X11 ◇ X13) ◇ (((X12 ◇ X12) ◇ X12) ◇ X13)))))) ◇ (X14 ◇ X14))) ◇ (X0 ◇ X0)))) = X9 := superpose eq66 eq14 -- superposition 14,66
  have eq13227 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X14 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ ((X3 ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4))) ◇ ((X5 ◇ X6) ◇ (X3 ◇ X6))) ◇ (((X7 ◇ X7) ◇ X8) ◇ (X5 ◇ X8))) ◇ ((X9 ◇ ((X10 ◇ X10) ◇ (X14 ◇ X14))) ◇ (X0 ◇ X0)))) = X9 := superpose eq588 eq12993 -- forward demodulation 12993,588
  have eq13466 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ ((X3 ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4))) ◇ ((X5 ◇ X6) ◇ (X3 ◇ X6))) ◇ (((X7 ◇ X7) ◇ X8) ◇ (X5 ◇ X8))) ◇ (X9 ◇ (X0 ◇ X0)))) = X9 := superpose eq9185 eq13227 -- forward demodulation 13227,9185
  have eq14002 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((X5 ◇ X5) ◇ ((X6 ◇ (X7 ◇ (((X6 ◇ X6) ◇ X6) ◇ (X8 ◇ ((X7 ◇ X9) ◇ (((X8 ◇ X8) ◇ X8) ◇ X9)))))) ◇ ((X10 ◇ (X11 ◇ X11)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (((X2 ◇ X3) ◇ (((((X4 ◇ X4) ◇ X4) ◇ ((X4 ◇ X4) ◇ X4)) ◇ ((X4 ◇ X4) ◇ X4)) ◇ X3)) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X4 ◇ X2)))))))) = X10 := superpose eq39 eq11 -- superposition 11,39
  have eq14346 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ ((X3 ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4))) ◇ ((X5 ◇ X6) ◇ (X3 ◇ X6))) ◇ (((X7 ◇ X7) ◇ X8) ◇ (X5 ◇ X8))) ◇ ((X9 ◇ (X10 ◇ (((X11 ◇ X12) ◇ (((((X13 ◇ X13) ◇ X13) ◇ ((X13 ◇ X13) ◇ X13)) ◇ ((X13 ◇ X13) ◇ X13)) ◇ X12)) ◇ (((X10 ◇ X10) ◇ X10) ◇ (X13 ◇ X11))))) ◇ (X0 ◇ X0)))) = X9 := superpose eq39 eq14 -- superposition 14,39
  have eq14418 (X9 X10 X11 X12 X13 : G) : (X9 ◇ (X10 ◇ (((X11 ◇ X12) ◇ (((((X13 ◇ X13) ◇ X13) ◇ ((X13 ◇ X13) ◇ X13)) ◇ ((X13 ◇ X13) ◇ X13)) ◇ X12)) ◇ (((X10 ◇ X10) ◇ X10) ◇ (X13 ◇ X11))))) = X9 := superpose eq13466 eq14346 -- forward demodulation 14346,13466
  have eq14749 (X0 X1 X5 X6 X7 X8 X9 X10 X11 : G) : ((X5 ◇ X5) ◇ ((X6 ◇ (X7 ◇ (((X6 ◇ X6) ◇ X6) ◇ (X8 ◇ ((X7 ◇ X9) ◇ (((X8 ◇ X8) ◇ X8) ◇ X9)))))) ◇ ((X10 ◇ (X11 ◇ X11)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))))) = X10 := superpose eq672 eq14002 -- forward demodulation 14002,672
  have eq15076 (X9 X10 : G) : (X9 ◇ (X10 ◇ X10)) = X9 := superpose eq672 eq14418 -- forward demodulation 14418,672
  have eq15164 (X5 X6 X7 X8 X9 X10 X11 : G) : ((X5 ◇ X5) ◇ ((X6 ◇ (X7 ◇ (((X6 ◇ X6) ◇ X6) ◇ (X8 ◇ ((X7 ◇ X9) ◇ (((X8 ◇ X8) ◇ X8) ◇ X9)))))) ◇ (X10 ◇ (X11 ◇ X11)))) = X10 := superpose eq9185 eq14749 -- forward demodulation 14749,9185
  have eq15345 (X5 X6 X7 X8 X9 X10 : G) : ((X5 ◇ X5) ◇ ((X6 ◇ (X7 ◇ (((X6 ◇ X6) ◇ X6) ◇ (X8 ◇ ((X7 ◇ X9) ◇ (((X8 ◇ X8) ◇ X8) ◇ X9)))))) ◇ X10)) = X10 := superpose eq15076 eq15164 -- forward demodulation 15164,15076
  have eq15422 (X5 X6 X10 : G) : ((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ X10)) = X10 := superpose eq588 eq15345 -- forward demodulation 15345,588
  have eq16026 (X0 X1 X2 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ ((X1 ◇ ((X0 ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ (((X3 ◇ X3) ◇ X3) ◇ (X5 ◇ ((X4 ◇ X6) ◇ (((X5 ◇ X5) ◇ X5) ◇ X6))))))))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ sK0)))) := superpose eq44 eq4147 -- superposition 4147,44
  have eq16066 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ (((X3 ◇ X3) ◇ X3) ◇ (X5 ◇ ((X4 ◇ X6) ◇ (((X5 ◇ X5) ◇ X5) ◇ X6)))))))) = ((X0 ◇ X7) ◇ (((X1 ◇ X1) ◇ X1) ◇ X7)) := superpose eq44 eq177 -- superposition 177,44
  have eq16067 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4))) ◇ X0)) = (X5 ◇ (((X6 ◇ ((X0 ◇ ((X6 ◇ X6) ◇ X6)) ◇ ((X7 ◇ X7) ◇ (X8 ◇ (X9 ◇ (((X8 ◇ X8) ◇ X8) ◇ (X10 ◇ ((X9 ◇ X11) ◇ (((X10 ◇ X10) ◇ X10) ◇ X11))))))))) ◇ X12) ◇ (((X5 ◇ X5) ◇ X5) ◇ X12))) := superpose eq44 eq18 -- superposition 18,44
  have eq16176 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X12 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4))) ◇ X0)) = (X5 ◇ (((X6 ◇ ((X0 ◇ ((X6 ◇ X6) ◇ X6)) ◇ ((X7 ◇ X7) ◇ (X8 ◇ X8)))) ◇ X12) ◇ (((X5 ◇ X5) ◇ X5) ◇ X12))) := superpose eq588 eq16067 -- forward demodulation 16067,588
  have eq16177 (X0 X1 X2 X3 X7 : G) : ((X0 ◇ X7) ◇ (((X1 ◇ X1) ◇ X1) ◇ X7)) = ((X0 ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) := superpose eq588 eq16066 -- forward demodulation 16066,588
  have eq16216 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((X1 ◇ ((X0 ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3)))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ sK0)))) := superpose eq588 eq16026 -- forward demodulation 16026,588
  have eq16589 (X0 X1 X2 X3 X4 X5 X6 X12 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4))) ◇ X0)) = (X5 ◇ (((X6 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X6))) ◇ X12) ◇ (((X5 ◇ X5) ◇ X5) ◇ X12))) := superpose eq9185 eq16176 -- forward demodulation 16176,9185
  have eq16590 (X0 X1 X7 : G) : (X0 ◇ ((X1 ◇ X1) ◇ X1)) = ((X0 ◇ X7) ◇ (((X1 ◇ X1) ◇ X1) ◇ X7)) := superpose eq9185 eq16177 -- forward demodulation 16177,9185
  have eq16626 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X1 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X1))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ sK0)))) := superpose eq9185 eq16216 -- forward demodulation 16216,9185
  have eq16929 (X0 X1 X2 X5 X6 X12 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = (X5 ◇ (((X6 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X6))) ◇ X12) ◇ (((X5 ◇ X5) ◇ X5) ◇ X12))) := superpose eq662 eq16589 -- forward demodulation 16589,662
  have eq17126 (X0 X1 X2 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = (X5 ◇ ((X6 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X6))) ◇ ((X5 ◇ X5) ◇ X5))) := superpose eq16590 eq16929 -- forward demodulation 16929,16590
  have eq17249 (X0 X5 X6 : G) : (X5 ◇ ((X6 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X6))) ◇ ((X5 ◇ X5) ◇ X5))) = X0 := superpose eq15422 eq17126 -- forward demodulation 17126,15422
  have eq74275 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X1 ◇ (sK0 ◇ ((X1 ◇ X1) ◇ X1))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ X0)))) := superpose eq42 eq16626 -- superposition 16626,42
  have eq74276 (X1 : G) : sK0 ≠ (sK1 ◇ ((X1 ◇ (sK0 ◇ ((X1 ◇ X1) ◇ X1))) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq15076 eq74275 -- forward demodulation 74275,15076
  subsumption eq74276 eq17249

theorem Equation42323216_implies_Equation67958015 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation67958015 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation67958182 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation67958182 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation67958395_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation67958395 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ X3)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X7 ◇ X7) ◇ X2) ◇ (X4 ◇ ((X0 ◇ X5) ◇ (((X6 ◇ X6) ◇ X4) ◇ X5))))))) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ X3))) ◇ ((X5 ◇ X6) ◇ (X0 ◇ X6)))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (X4 ◇ ((X0 ◇ X5) ◇ (((X6 ◇ X6) ◇ X4) ◇ X5)))) ◇ X0))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X3) ◇ (((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ X2)) ◇ X3)) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq22 (X0 X1 X2 X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ (((X0 ◇ X5) ◇ (((X6 ◇ X6) ◇ (X4 ◇ X4)) ◇ X5)) ◇ X1)) = ((X1 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq6 eq11 -- superposition 11,6
  have eq30 (X0 X1 X2 X6 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X2)) = ((X6 ◇ X6) ◇ (X1 ◇ X2)) := superpose eq11 eq11 -- superposition 11,11
  have eq42 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2)))) = X2 := superpose eq11 eq6 -- superposition 6,11
  have eq49 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X6 ◇ X6) ◇ (X5 ◇ ((X0 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X5))) ◇ X1)))) = X0 := superpose eq11 eq6 -- superposition 6,11
  have eq91 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ X3) ◇ (((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ (X6 ◇ ((X2 ◇ X7) ◇ (((X8 ◇ X8) ◇ X6) ◇ X7))))) ◇ X3)) = X0 := superpose eq9 eq11 -- superposition 11,9
  have eq99 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ X3)) = X0 := superpose eq6 eq91 -- forward demodulation 91,6
  have eq172 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ ((X3 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X4)))) = X3 := superpose eq30 eq6 -- superposition 6,30
  have eq181 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X8 ◇ X8) = ((X3 ◇ X3) ◇ ((X4 ◇ ((X5 ◇ X6) ◇ (((X7 ◇ X7) ◇ X4) ◇ X6))) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X5 ◇ (X1 ◇ X2))))) := superpose eq30 eq9 -- superposition 9,30
  have eq185 (X0 X8 : G) : (X0 ◇ X0) = (X8 ◇ X8) := superpose eq9 eq181 -- forward demodulation 181,9
  have eq232 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) := superpose eq6 eq10 -- superposition 10,6
  have eq343 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X4))) ◇ (X0 ◇ X0))) = X3 := superpose eq185 eq9 -- superposition 9,185
  have eq344 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq185 eq7 -- superposition 7,185
  have eq463 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X9 ◇ X9) = ((X10 ◇ X10) ◇ (X8 ◇ (((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) ◇ X4) ◇ (((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ X8))) ◇ X4)))) := superpose eq11 eq8 -- superposition 8,11
  have eq466 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X9 ◇ X9) = ((X10 ◇ X10) ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ ((X3 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X4)))) ◇ X6) ◇ (((X7 ◇ X7) ◇ ((X8 ◇ X8) ◇ X3)) ◇ X6))) := superpose eq11 eq8 -- superposition 8,11
  have eq528 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X4))) ◇ (X0 ◇ X0))) = (X6 ◇ (((X7 ◇ X7) ◇ X3) ◇ (X8 ◇ ((X6 ◇ X9) ◇ (((X10 ◇ X10) ◇ X8) ◇ X9))))) := superpose eq8 eq9 -- superposition 9,8
  have eq540 (X3 X6 X7 X8 X9 X10 : G) : (X6 ◇ (((X7 ◇ X7) ◇ X3) ◇ (X8 ◇ ((X6 ◇ X9) ◇ (((X10 ◇ X10) ◇ X8) ◇ X9))))) = X3 := superpose eq343 eq528 -- forward demodulation 528,343
  have eq542 (X3 X6 X7 X8 X9 X10 : G) : (X9 ◇ X9) = ((X10 ◇ X10) ◇ ((X3 ◇ X6) ◇ (((X7 ◇ X7) ◇ ((X8 ◇ X8) ◇ X3)) ◇ X6))) := superpose eq172 eq466 -- forward demodulation 466,172
  have eq545 (X0 X1 X2 X3 X9 : G) : (X9 ◇ X9) = (X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) := superpose eq49 eq463 -- forward demodulation 463,49
  have eq667 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ sK1) ◇ sK2))) := superpose eq232 eq344 -- superposition 344,232
  have eq849 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X0))) = X3 := superpose eq185 eq42 -- superposition 42,185
  have eq926 (X0 X1 X2 X3 X4 X6 : G) : sK0 ≠ (sK1 ◇ (((((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1)))) ◇ (X6 ◇ X6))) ◇ sK0) ◇ sK2) ◇ ((((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1)))) ◇ (X6 ◇ X6))) ◇ sK1) ◇ sK2))) := superpose eq11 eq667 -- superposition 667,11
  have eq966 (X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1))) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1))) ◇ sK1) ◇ sK2))) := superpose eq849 eq926 -- forward demodulation 926,849
  have eq1015 (X0 X1 X3 X4 : G) : (((X0 ◇ X0) ◇ X3) ◇ (((X4 ◇ X4) ◇ X1) ◇ X3)) = X1 := superpose eq185 eq99 -- superposition 99,185
  have eq1589 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) ◇ sK0) ◇ sK2) ◇ (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq42 eq966 -- superposition 966,42
  have eq2087 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ ((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ X1))) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ ((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ X1))) ◇ sK1) ◇ sK2))) := superpose eq99 eq1589 -- superposition 1589,99
  have eq2862 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ ((X1 ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ ((X1 ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0))) ◇ sK1) ◇ sK2))) := superpose eq185 eq2087 -- superposition 2087,185
  have eq2938 (X0 X1 X2 X3 X4 X5 X7 X8 X9 : G) : (X4 ◇ X0) = (X5 ◇ (((X0 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X1)) ◇ (X7 ◇ ((X5 ◇ X8) ◇ (((X9 ◇ X9) ◇ X7) ◇ X8))))) := superpose eq11 eq540 -- superposition 540,11
  have eq3066 (X0 X1 X3 X4 X5 : G) : (X1 ◇ X0) = ((X1 ◇ X3) ◇ (((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ X0)) ◇ X3)) := superpose eq99 eq540 -- superposition 540,99
  have eq3112 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X1) ◇ X3))) ◇ X5) ◇ (((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ ((X8 ◇ X8) ◇ X0))) ◇ X5)) = X0 := superpose eq540 eq11 -- superposition 11,540
  have eq3180 (X0 X1 X5 X6 X7 X8 : G) : (((X1 ◇ X1) ◇ X5) ◇ (((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ ((X8 ◇ X8) ◇ X0))) ◇ X5)) = X0 := superpose eq1015 eq3112 -- forward demodulation 3112,1015
  have eq3264 (X0 X4 X5 X7 X8 X9 : G) : (X4 ◇ X0) = (X5 ◇ ((X0 ◇ X4) ◇ (X7 ◇ ((X5 ◇ X8) ◇ (((X9 ◇ X9) ◇ X7) ◇ X8))))) := superpose eq3066 eq2938 -- forward demodulation 2938,3066
  have eq3270 (X0 X1 X8 : G) : ((X1 ◇ X1) ◇ ((X8 ◇ X8) ◇ X0)) = X0 := superpose eq3066 eq3180 -- forward demodulation 3180,3066
  have eq3536 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X9 ◇ X9) ◇ (X8 ◇ X5)) = ((X5 ◇ ((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ X8))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ X2)))) := superpose eq542 eq11 -- superposition 11,542
  have eq3554 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X7 ◇ X8) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ X2))) ◇ X8)))) = X7 := superpose eq542 eq6 -- superposition 6,542
  have eq3559 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ X8) ◇ X5)) = ((X5 ◇ X6) ◇ (((X7 ◇ X7) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ X2)))) ◇ X6)) := superpose eq542 eq11 -- superposition 11,542
  have eq3619 (X0 X1 X2 X3 X4 X5 X7 X8 X9 X10 : G) : (X5 ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ X2))) ◇ X7) ◇ (X8 ◇ ((X5 ◇ X9) ◇ (((X10 ◇ X10) ◇ X8) ◇ X9))))) = X7 := superpose eq542 eq540 -- superposition 540,542
  have eq3841 (X0 X1 X2 X3 X4 X7 : G) : (X7 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ X2)))) = X7 := superpose eq3264 eq3619 -- forward demodulation 3619,3264
  have eq3895 (X1 X2 X3 X4 X5 X8 X9 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ X8) ◇ X5)) = (X5 ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ X2))) := superpose eq3066 eq3559 -- forward demodulation 3559,3066
  have eq3900 (X0 X1 X2 X3 X4 X7 X8 : G) : ((X7 ◇ X8) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ X2))) ◇ X8)) = X7 := superpose eq3270 eq3554 -- forward demodulation 3554,3270
  have eq3908 (X0 X1 X5 X6 X7 X8 X9 : G) : ((X9 ◇ X9) ◇ (X8 ◇ X5)) = ((X5 ◇ ((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ X8))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq3066 eq3536 -- forward demodulation 3536,3066
  have eq4056 (X0 X1 X7 : G) : (X7 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) = X7 := superpose eq3066 eq3841 -- forward demodulation 3841,3066
  have eq4067 (X1 X5 X8 X9 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ X8) ◇ X5)) = (X5 ◇ (X1 ◇ X1)) := superpose eq3066 eq3895 -- forward demodulation 3895,3066
  have eq4070 (X0 X1 X7 X8 : G) : ((X7 ◇ X8) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X8)) = X7 := superpose eq3066 eq3900 -- forward demodulation 3900,3066
  have eq4072 (X0 X1 X5 X8 X9 : G) : ((X9 ◇ X9) ◇ (X8 ◇ X5)) = ((X5 ◇ X8) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq3270 eq3908 -- forward demodulation 3908,3270
  have eq4114 (X1 X5 : G) : (X5 ◇ (X1 ◇ X1)) = X5 := superpose eq3270 eq4067 -- forward demodulation 4067,3270
  have eq4115 (X5 X8 X9 : G) : (X5 ◇ X8) = ((X9 ◇ X9) ◇ (X8 ◇ X5)) := superpose eq4056 eq4072 -- forward demodulation 4072,4056
  have eq4472 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ X3)) ◇ (((X0 ◇ X6) ◇ (X7 ◇ X6)) ◇ X8))) = (X0 ◇ (X2 ◇ (((X9 ◇ X9) ◇ X7) ◇ X8))) := superpose eq99 eq22 -- superposition 22,99
  have eq4499 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ ((((((X0 ◇ X2) ◇ (X3 ◇ X2)) ◇ X4) ◇ X5) ◇ (((X6 ◇ X6) ◇ (X7 ◇ X7)) ◇ X5)) ◇ X8)) = ((X8 ◇ (((X9 ◇ X9) ◇ X3) ◇ X4)) ◇ X0) := superpose eq99 eq22 -- superposition 22,99
  have eq4591 (X0 X1 X2 X3 X5 X6 X7 X8 X9 X10 : G) : (((X2 ◇ X5) ◇ (((X6 ◇ X6) ◇ (X7 ◇ X7)) ◇ X5)) ◇ X0) = (X3 ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X8 ◇ ((X3 ◇ X9) ◇ (((X10 ◇ X10) ◇ X8) ◇ X9))))) := superpose eq22 eq540 -- superposition 540,22
  have eq4736 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X2)) ◇ ((X5 ◇ X6) ◇ (((X7 ◇ X7) ◇ X1) ◇ X6)))) = X5 := superpose eq22 eq6 -- superposition 6,22
  have eq4865 (X0 X1 X2 X3 X4 X5 X7 : G) : sK0 ≠ (sK1 ◇ ((((X5 ◇ ((X5 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X2)) ◇ X1))) ◇ (X7 ◇ X7))) ◇ sK0) ◇ sK2) ◇ (((X5 ◇ ((X5 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X2)) ◇ X1))) ◇ (X7 ◇ X7))) ◇ sK1) ◇ sK2))) := superpose eq22 eq2862 -- superposition 2862,22
  have eq4901 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((X5 ◇ (X5 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X2)) ◇ X1)))) ◇ sK0) ◇ sK2) ◇ (((X5 ◇ (X5 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X2)) ◇ X1)))) ◇ sK1) ◇ sK2))) := superpose eq4114 eq4865 -- forward demodulation 4865,4114
  have eq5029 (X1 X2 X3 X4 X5 X6 X7 : G) : (((X5 ◇ X6) ◇ (((X7 ◇ X7) ◇ X1) ◇ X6)) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X2))) = X5 := superpose eq4115 eq4736 -- forward demodulation 4736,4115
  have eq5163 (X0 X1 X2 X5 X6 X7 : G) : (((X2 ◇ X5) ◇ (((X6 ◇ X6) ◇ (X7 ◇ X7)) ◇ X5)) ◇ X0) = ((X2 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq3264 eq4591 -- forward demodulation 4591,3264
  have eq5245 (X0 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X8 ◇ (((X9 ◇ X9) ◇ X3) ◇ X4)) ◇ X0) = (X8 ◇ (((((X0 ◇ X2) ◇ (X3 ◇ X2)) ◇ X4) ◇ X5) ◇ (((X6 ◇ X6) ◇ (X7 ◇ X7)) ◇ X5))) := superpose eq4115 eq4499 -- forward demodulation 4499,4115
  have eq5272 (X0 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X0 ◇ (X2 ◇ (((X9 ◇ X9) ◇ X7) ◇ X8))) = ((((X0 ◇ X6) ◇ (X7 ◇ X6)) ◇ X8) ◇ ((X2 ◇ X3) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ X3))) := superpose eq4115 eq4472 -- forward demodulation 4472,4115
  have eq5460 (X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((X5 ◇ (X5 ◇ (X1 ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X2))))) ◇ sK0) ◇ sK2) ◇ (((X5 ◇ (X5 ◇ (X1 ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X2))))) ◇ sK1) ◇ sK2))) := superpose eq4115 eq4901 -- forward demodulation 4901,4115
  have eq5580 (X1 X5 X6 X7 : G) : (((X5 ◇ X6) ◇ (((X7 ◇ X7) ◇ X1) ◇ X6)) ◇ X1) = X5 := superpose eq4070 eq5029 -- forward demodulation 5029,4070
  have eq5677 (X0 X1 X2 : G) : (X2 ◇ X0) = ((X2 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq4070 eq5163 -- forward demodulation 5163,4070
  have eq5743 (X0 X2 X3 X4 X8 X9 : G) : ((X8 ◇ (((X9 ◇ X9) ◇ X3) ◇ X4)) ◇ X0) = (X8 ◇ (((X0 ◇ X2) ◇ (X3 ◇ X2)) ◇ X4)) := superpose eq4070 eq5245 -- forward demodulation 5245,4070
  have eq5770 (X0 X2 X6 X7 X8 X9 : G) : (X0 ◇ (X2 ◇ (((X9 ◇ X9) ◇ X7) ◇ X8))) = ((((X0 ◇ X6) ◇ (X7 ◇ X6)) ◇ X8) ◇ X2) := superpose eq4070 eq5272 -- forward demodulation 5272,4070
  have eq5928 (X1 X5 : G) : sK0 ≠ (sK1 ◇ ((((X5 ◇ (X5 ◇ (X1 ◇ X1))) ◇ sK0) ◇ sK2) ◇ (((X5 ◇ (X5 ◇ (X1 ◇ X1))) ◇ sK1) ◇ sK2))) := superpose eq4070 eq5460 -- forward demodulation 5460,4070
  have eq6112 (X0 X3 X4 X8 X9 : G) : ((X8 ◇ (((X9 ◇ X9) ◇ X3) ◇ X4)) ◇ X0) = (X8 ◇ ((X0 ◇ X3) ◇ X4)) := superpose eq5677 eq5743 -- forward demodulation 5743,5677
  have eq6137 (X0 X2 X7 X8 X9 : G) : (X0 ◇ (X2 ◇ (((X9 ◇ X9) ◇ X7) ◇ X8))) = (((X0 ◇ X7) ◇ X8) ◇ X2) := superpose eq5677 eq5770 -- forward demodulation 5770,5677
  have eq6274 (X1 X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ (X5 ◇ (X1 ◇ X1))) ◇ sK0) ◇ ((X5 ◇ (X5 ◇ (X1 ◇ X1))) ◇ sK1))) := superpose eq5677 eq5928 -- forward demodulation 5928,5677
  have eq6490 (X5 : G) : sK0 ≠ (sK1 ◇ (((X5 ◇ X5) ◇ sK0) ◇ ((X5 ◇ X5) ◇ sK1))) := superpose eq4114 eq6274 -- forward demodulation 6274,4114
  have eq6835 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) ◇ sK0) ◇ ((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) ◇ sK1))) := superpose eq545 eq6490 -- superposition 6490,545
  have eq6838 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) ◇ sK0) ◇ (X0 ◇ ((sK1 ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))))) := superpose eq6112 eq6835 -- forward demodulation 6835,6112
  have eq6850 (X0 X1 X2 X3 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2)))) := superpose eq3264 eq6838 -- forward demodulation 6838,3264
  have eq6861 (X0 X2 X3 : G) : sK0 ≠ (((sK0 ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2)) ◇ X0) := superpose eq6137 eq6850 -- forward demodulation 6850,6137
  subsumption eq6861 eq5580

theorem Equation42323216_implies_Equation67958395 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation67958395 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation68185686 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation68185686 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation68189095_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation68189095 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1))) ◇ ((X4 ◇ X0) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X1))))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ ((X0 ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2))) ◇ (X1 ◇ ((X0 ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ (X4 ◇ ((X5 ◇ ((X1 ◇ ((X0 ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2))) ◇ X4)) ◇ X0))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 : G) : ((((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) ◇ (X0 ◇ (X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X0 ◇ X0))))) = X1 := superpose eq6 eq6 -- superposition 6,6
  have eq25 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1))) ◇ (X4 ◇ (X0 ◇ ((X2 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1))) ◇ (X2 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)))))))) = X4 := superpose eq6 eq11 -- superposition 11,6
  have eq30 (X0 X1 : G) : (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) = X0 := superpose eq11 eq6 -- superposition 6,11
  have eq53 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))))) = X0 := superpose eq30 eq6 -- superposition 6,30
  have eq102 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) = X1 := superpose eq30 eq8 -- superposition 8,30
  have eq126 (X0 X1 : G) : (X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X1 := superpose eq53 eq102 -- forward demodulation 102,53
  have eq171 (X0 X1 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ X0)) = X0 := superpose eq126 eq11 -- superposition 11,126
  have eq198 (X0 X1 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X0)) = X0 := superpose eq126 eq171 -- forward demodulation 171,126
  have eq280 (X0 X1 X2 X3 : G) : (X2 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1))) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) := superpose eq6 eq198 -- superposition 198,6
  have eq282 (X0 X1 X2 : G) : (X2 ◇ (X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X2 ◇ X2)))) = (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ X0) := superpose eq11 eq198 -- superposition 198,11
  have eq283 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ ((X3 ◇ (X1 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X0 ◇ X3) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X1)))) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X0) := superpose eq8 eq198 -- superposition 198,8
  have eq286 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq126 eq198 -- superposition 198,126
  have eq298 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq198 eq126 -- superposition 126,198
  have eq310 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq198 eq126 -- superposition 126,198
  have eq314 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ ((X3 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X4 ◇ X4) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))))) = X3 := superpose eq198 eq8 -- superposition 8,198
  have eq345 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ ((X3 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (X4 ◇ X4)))) = X3 := superpose eq126 eq314 -- forward demodulation 314,126
  have eq360 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq298 eq286 -- forward demodulation 286,298
  have eq363 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ ((X3 ◇ (X1 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X0 ◇ X3) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X1)))) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) := superpose eq310 eq283 -- forward demodulation 283,310
  have eq364 (X0 X1 X2 : G) : (X2 ◇ (X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X2 ◇ X2)))) = ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0) := superpose eq310 eq282 -- forward demodulation 282,310
  have eq366 (X0 X1 X2 X3 : G) : (X2 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1))) = ((X1 ◇ X1) ◇ X0) := superpose eq310 eq280 -- forward demodulation 280,310
  have eq379 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ (X3 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) = X3 := superpose eq298 eq345 -- forward demodulation 345,298
  have eq386 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq298 eq360 -- forward demodulation 360,298
  have eq388 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ ((X3 ◇ (X1 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X0 ◇ X3) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X1)))) := superpose eq310 eq363 -- forward demodulation 363,310
  have eq389 (X0 X1 X2 : G) : (X2 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2))) = ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0) := superpose eq298 eq364 -- forward demodulation 364,298
  have eq397 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ X3)) = X3 := superpose eq126 eq379 -- forward demodulation 379,126
  have eq401 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq298 eq386 -- forward demodulation 386,298
  have eq403 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ ((X3 ◇ (X1 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X0 ◇ X3) ◇ (X5 ◇ X5))) := superpose eq298 eq388 -- forward demodulation 388,298
  have eq408 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ X3) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) = X3 := superpose eq389 eq397 -- forward demodulation 397,389
  have eq411 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ ((X3 ◇ (X1 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X1))) ◇ (X0 ◇ X3)) := superpose eq298 eq403 -- forward demodulation 403,298
  have eq414 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ X3)) = X3 := superpose eq126 eq408 -- forward demodulation 408,126
  have eq415 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X0) = (((X1 ◇ X1) ◇ X3) ◇ (X0 ◇ X3)) := superpose eq366 eq411 -- forward demodulation 411,366
  have eq417 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ (X0 ◇ (X2 ◇ X2))) ◇ X3)) = X3 := superpose eq298 eq414 -- forward demodulation 414,298
  have eq419 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X3)) = X3 := superpose eq298 eq417 -- forward demodulation 417,298
  have eq622 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X1 ◇ (X2 ◇ ((X0 ◇ X0) ◇ X1)))) = X2 := superpose eq298 eq11 -- superposition 11,298
  have eq642 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2))) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ ((X4 ◇ X4) ◇ ((X5 ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ X1))) = X5 := superpose eq298 eq10 -- superposition 10,298
  have eq690 (X0 X1 X2 X3 X5 : G) : ((X5 ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ X1) = X5 := superpose eq419 eq642 -- forward demodulation 642,419
  have eq703 (X0 X1 X2 : G) : (X1 ◇ ((X1 ◇ (X2 ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X0 ◇ X0) ◇ X1))) = X2 := superpose eq389 eq622 -- forward demodulation 622,389
  have eq714 (X1 X2 X5 : G) : ((X5 ◇ ((X2 ◇ X2) ◇ X1)) ◇ X1) = X5 := superpose eq366 eq690 -- forward demodulation 690,366
  have eq1379 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq401 eq7 -- superposition 7,401
  have eq5553 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ X5) = (((X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3)))) ◇ (X5 ◇ X0)) := superpose eq419 eq10 -- superposition 10,419
  have eq5659 (X0 X2 X3 X5 : G) : (((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X5) = ((((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X0)) ◇ ((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X0))) ◇ (X5 ◇ X0)) := superpose eq366 eq5553 -- forward demodulation 5553,366
  have eq5758 (X0 X2 X3 X5 : G) : (((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X5) = (((X2 ◇ X2) ◇ X0) ◇ ((X5 ◇ X0) ◇ ((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X0)))) := superpose eq389 eq5659 -- forward demodulation 5659,389
  have eq5819 (X0 X2 X5 : G) : (X0 ◇ X5) = (((X2 ◇ X2) ◇ X0) ◇ ((X5 ◇ X0) ◇ X0)) := superpose eq419 eq5758 -- forward demodulation 5758,419
  have eq5858 (X0 X2 X5 : G) : (X0 ◇ X5) = ((X2 ◇ X2) ◇ (X5 ◇ X0)) := superpose eq415 eq5819 -- forward demodulation 5819,415
  have eq6054 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X0 ◇ (X2 ◇ ((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))))))) ◇ ((X5 ◇ X0) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2)))) ◇ (((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X0 ◇ (X2 ◇ ((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))))))) ◇ ((X5 ◇ X0) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2))))) ◇ (X7 ◇ ((X8 ◇ ((((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X0 ◇ (X2 ◇ ((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))))))) ◇ ((X5 ◇ X0) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2)))) ◇ X7)) ◇ X5))) = X8 := superpose eq25 eq10 -- superposition 10,25
  have eq6061 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X8 ◇ ((((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X0 ◇ (X2 ◇ ((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))))))) ◇ ((X5 ◇ X0) ◇ ((X6 ◇ X6) ◇ (X2 ◇ X2)))) ◇ X7)) ◇ X5) ◇ X7) = X8 := superpose eq5858 eq6054 -- forward demodulation 6054,5858
  have eq6187 (X0 X1 X2 X3 X4 X5 X7 X8 : G) : (((X8 ◇ ((((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X0 ◇ (X2 ◇ ((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))))))) ◇ ((X5 ◇ X0) ◇ (X2 ◇ X2))) ◇ X7)) ◇ X5) ◇ X7) = X8 := superpose eq5858 eq6061 -- forward demodulation 6061,5858
  have eq6313 (X0 X1 X2 X3 X4 X5 X7 X8 : G) : (((X8 ◇ ((((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X0 ◇ (X2 ◇ ((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))))))) ◇ (X5 ◇ X0)) ◇ X7)) ◇ X5) ◇ X7) = X8 := superpose eq298 eq6187 -- forward demodulation 6187,298
  have eq6423 (X0 X1 X2 X3 X4 X5 X7 X8 : G) : (((X8 ◇ ((((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X0 ◇ X2)) ◇ (X5 ◇ X0)) ◇ X7)) ◇ X5) ◇ X7) = X8 := superpose eq298 eq6313 -- forward demodulation 6313,298
  have eq6513 (X0 X2 X3 X5 X7 X8 : G) : (((X8 ◇ (((((X3 ◇ X3) ◇ X2) ◇ (X0 ◇ X2)) ◇ (X5 ◇ X0)) ◇ X7)) ◇ X5) ◇ X7) = X8 := superpose eq366 eq6423 -- forward demodulation 6423,366
  have eq6586 (X0 X3 X5 X7 X8 : G) : (((X8 ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X5 ◇ X0)) ◇ X7)) ◇ X5) ◇ X7) = X8 := superpose eq415 eq6513 -- forward demodulation 6513,415
  have eq6633 (X3 X5 X7 X8 : G) : (((X8 ◇ (((X3 ◇ X3) ◇ X5) ◇ X7)) ◇ X5) ◇ X7) = X8 := superpose eq415 eq6586 -- forward demodulation 6586,415
  have eq8000 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq714 eq1379 -- superposition 1379,714
  have eq8027 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ ((X6 ◇ X6) ◇ ((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ X5))) = (((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3)))) ◇ (X5 ◇ (X0 ◇ X2))) := superpose eq714 eq10 -- superposition 10,714
  have eq8040 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ ((X6 ◇ X6) ◇ ((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ X5))) = ((X0 ◇ X2) ◇ X5) := superpose eq5858 eq8027 -- forward demodulation 8027,5858
  have eq8066 (X0 : G) : sK0 ≠ (sK1 ◇ (((sK1 ◇ (sK0 ◇ ((X0 ◇ X0) ◇ sK1))) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq389 eq8000 -- forward demodulation 8000,389
  have eq8119 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (X5 ◇ (X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))))) = ((X0 ◇ X2) ◇ X5) := superpose eq5858 eq8040 -- forward demodulation 8040,5858
  have eq8178 (X0 X2 X3 X5 : G) : ((X0 ◇ X2) ◇ X5) = (X0 ◇ (X5 ◇ ((X3 ◇ X3) ◇ X2))) := superpose eq366 eq8119 -- forward demodulation 8119,366
  have eq33661 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ (((X3 ◇ X3) ◇ (X1 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X1))) := superpose eq6633 eq6 -- superposition 6,6633
  have eq33710 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ X1) ◇ ((X3 ◇ X3) ◇ (X1 ◇ X2))) := superpose eq8178 eq33661 -- forward demodulation 33661,8178
  have eq33819 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq5858 eq33710 -- forward demodulation 33710,5858
  have eq33877 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq5858 eq33819 -- forward demodulation 33819,5858
  have eq34432 (X0 : G) : sK0 ≠ (sK1 ◇ ((sK1 ◇ (sK0 ◇ ((X0 ◇ X0) ◇ sK1))) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq33877 eq8066 -- superposition 8066,33877
  subsumption eq34432 eq703

theorem Equation42323216_implies_Equation68189095 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation68189095 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation68189903 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation68189903 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation68189965 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation68189965 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation67957244_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation67957244
#print axioms HNAllLaws.Equation67957681_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation67957681
#print axioms HNAllLaws.Equation67957848_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation67957848
#print axioms HNAllLaws.Equation67958015_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation67958015
#print axioms HNAllLaws.Equation42323216_implies_Equation67958182
#print axioms HNAllLaws.Equation67958395_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation67958395
#print axioms HNAllLaws.Equation42323216_implies_Equation68185686
#print axioms HNAllLaws.Equation68189095_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation68189095
#print axioms HNAllLaws.Equation42323216_implies_Equation68189903
#print axioms HNAllLaws.Equation42323216_implies_Equation68189965
