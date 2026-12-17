import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation42323216_implies_Equation102744082 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation102744082 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation102747350_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation102747350 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X1 ◇ X2) ◇ X0)) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X3) ◇ (X1 ◇ X3)) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((((X1 ◇ X2) ◇ X0) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4))) := superpose eq6 eq6 -- superposition 6,6
  have eq34 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = ((X0 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq9 eq9 -- superposition 9,9
  have eq63 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X3) ◇ X4) ◇ (X5 ◇ X4)) = (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X5 ◇ (X2 ◇ X3))) := superpose eq34 eq34 -- superposition 34,34
  have eq68 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X4) ◇ ((X0 ◇ X5) ◇ X4)) = ((X3 ◇ (X2 ◇ X5)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) := superpose eq34 eq34 -- superposition 34,34
  have eq94 (X0 X1 X2 X3 : G) : (((X0 ◇ X1) ◇ ((X0 ◇ X2) ◇ X1)) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X3))) = X0 := superpose eq34 eq6 -- superposition 6,34
  have eq99 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X3) = (((X0 ◇ X0) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) ◇ ((X3 ◇ X4) ◇ (X0 ◇ X4))) := superpose eq34 eq6 -- superposition 6,34
  have eq130 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) ◇ ((X3 ◇ X4) ◇ (X0 ◇ X4))) = X0 := superpose eq34 eq94 -- superposition 94,34
  have eq408 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X3 ◇ X2) ◇ X5) = (((X0 ◇ X0) ◇ ((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X4) ◇ (X1 ◇ X4)))) ◇ ((X5 ◇ X6) ◇ (X0 ◇ X6))) := superpose eq68 eq6 -- superposition 6,68
  have eq454 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X1) ◇ X2) ◇ ((X3 ◇ X1) ◇ X2)) = (((X0 ◇ X4) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5)) := superpose eq68 eq63 -- superposition 63,68
  have eq504 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X0 ◇ X4) ◇ (X5 ◇ X4)) ◇ X6) = (((X7 ◇ X7) ◇ ((X7 ◇ (X3 ◇ (X5 ◇ X1))) ◇ (((X0 ◇ X1) ◇ X2) ◇ (X3 ◇ X2)))) ◇ ((X6 ◇ X8) ◇ (X7 ◇ X8))) := superpose eq63 eq99 -- superposition 99,63
  have eq529 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X4 ◇ ((X0 ◇ X5) ◇ (X6 ◇ X5))) = (((X7 ◇ X7) ◇ ((X7 ◇ X8) ◇ (X4 ◇ X8))) ◇ ((((X0 ◇ X1) ◇ X2) ◇ (X3 ◇ X2)) ◇ (X7 ◇ (X3 ◇ (X6 ◇ X1))))) := superpose eq63 eq99 -- superposition 99,63
  have eq547 (X0 X1 X2 X3 X4 X5 X6 : G) : (X5 ◇ (X0 ◇ X4)) = (((X3 ◇ X3) ◇ ((X3 ◇ X6) ◇ (X5 ◇ X6))) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X3 ◇ (X2 ◇ X4)))) := superpose eq63 eq99 -- superposition 99,63
  have eq555 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X4) ◇ (X1 ◇ X4)) = (X0 ◇ ((X1 ◇ X2) ◇ (((X1 ◇ X1) ◇ X3) ◇ (X0 ◇ X3)))) := superpose eq99 eq9 -- superposition 9,99
  have eq588 (X0 X1 X4 X5 X6 : G) : (X4 ◇ ((X0 ◇ X5) ◇ (X6 ◇ X5))) = (X4 ◇ ((X0 ◇ X1) ◇ (X6 ◇ X1))) := superpose eq547 eq529 -- forward demodulation 529,547
  have eq589 (X0 X1 X4 X5 X6 : G) : (((X0 ◇ X4) ◇ (X5 ◇ X4)) ◇ X6) = (((X0 ◇ X1) ◇ (X5 ◇ X1)) ◇ X6) := superpose eq408 eq504 -- forward demodulation 504,408
  have eq1742 (X0 X1 X2 : G) : (X1 ◇ X0) = ((((X1 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X0) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) := superpose eq6 eq555 -- superposition 555,6
  have eq1863 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X1) ◇ X2) ◇ (X3 ◇ X2)) = (X0 ◇ ((X3 ◇ X4) ◇ (((X3 ◇ X3) ◇ X1) ◇ X4))) := superpose eq555 eq588 -- superposition 588,555
  have eq1948 (X0 X1 X2 X3 : G) : (X0 ◇ X2) = ((((X0 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)) := superpose eq588 eq1742 -- superposition 1742,588
  have eq2029 (X0 X2 X3 : G) : (X0 ◇ X0) = ((((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2) ◇ X3) ◇ ((X0 ◇ X2) ◇ X3)) := superpose eq1742 eq454 -- superposition 454,1742
  have eq3037 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X0 ◇ X1) ◇ (X4 ◇ ((X0 ◇ X0) ◇ X3))) = (X5 ◇ ((X4 ◇ (((X0 ◇ ((X0 ◇ X2) ◇ (X0 ◇ X2))) ◇ X1) ◇ X3)) ◇ (((X4 ◇ X4) ◇ X6) ◇ (X5 ◇ X6)))) := superpose eq1948 eq555 -- superposition 555,1948
  have eq3043 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((X0 ◇ ((X0 ◇ X2) ◇ (X0 ◇ X2))) ◇ X1) ◇ X3) ◇ X6) ◇ (X4 ◇ X6)) ◇ X5) = (((X0 ◇ X1) ◇ (X4 ◇ ((X0 ◇ X0) ◇ X3))) ◇ X5) := superpose eq1948 eq589 -- superposition 589,1948
  have eq3045 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X2 ◇ X3) ◇ ((((X0 ◇ ((X0 ◇ X4) ◇ (X0 ◇ X4))) ◇ X1) ◇ X5) ◇ X3)) ◇ X6) = (((X2 ◇ ((X0 ◇ X0) ◇ X5)) ◇ (X0 ◇ X1)) ◇ X6) := superpose eq1948 eq589 -- superposition 589,1948
  have eq3323 (X0 X1 X2 X3 X4 X5 : G) : (X4 ◇ ((X3 ◇ (((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X1) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X5) ◇ (X4 ◇ X5)))) = ((X0 ◇ X0) ◇ (X3 ◇ ((X0 ◇ X1) ◇ X2))) := superpose eq2029 eq555 -- superposition 555,2029
  have eq3329 (X0 X1 X2 X3 X4 X5 : G) : ((((((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X1) ◇ X2) ◇ X5) ◇ (X3 ◇ X5)) ◇ X4) = (((X0 ◇ X0) ◇ (X3 ◇ ((X0 ◇ X1) ◇ X2))) ◇ X4) := superpose eq2029 eq589 -- superposition 589,2029
  have eq3331 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ ((X0 ◇ X3) ◇ X4)) ◇ (X0 ◇ X0)) ◇ X5) = (((X1 ◇ X2) ◇ ((((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X3) ◇ X4) ◇ X2)) ◇ X5) := superpose eq2029 eq589 -- superposition 589,2029
  have eq3337 (X0 X1 X3 X4 X5 : G) : (((X1 ◇ ((X0 ◇ X3) ◇ X4)) ◇ (X0 ◇ X0)) ◇ X5) = (((X1 ◇ ((X0 ◇ X0) ◇ X4)) ◇ (X0 ◇ X3)) ◇ X5) := superpose eq3045 eq3331 -- forward demodulation 3331,3045
  have eq3339 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X1) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X2))) ◇ X4) = (((X0 ◇ X0) ◇ (X3 ◇ ((X0 ◇ X1) ◇ X2))) ◇ X4) := superpose eq3043 eq3329 -- forward demodulation 3329,3043
  have eq3345 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X2))) = ((X0 ◇ X0) ◇ (X3 ◇ ((X0 ◇ X1) ◇ X2))) := superpose eq3037 eq3323 -- forward demodulation 3323,3037
  have eq3979 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X1) ◇ ((X0 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X1))) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X3))) = X0 := superpose eq3345 eq130 -- superposition 130,3345
  have eq4186 (X0 X2 : G) : ((X0 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X2) = X0 := superpose eq99 eq3979 -- forward demodulation 3979,99
  have eq4233 (X0 X1 X2 X3 : G) : (X0 ◇ X3) = (((X0 ◇ X3) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ X2)) ◇ X2) := superpose eq589 eq4186 -- superposition 4186,589
  have eq4244 (X0 X1 X2 : G) : ((X0 ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) ◇ (X2 ◇ X0)) = X0 := superpose eq588 eq4186 -- superposition 4186,588
  have eq4275 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X1) ◇ ((X0 ◇ (X0 ◇ X0)) ◇ X1)) := superpose eq4186 eq2029 -- superposition 2029,4186
  have eq4276 (X0 X1 : G) : ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = (X0 ◇ (X0 ◇ X0)) := superpose eq4186 eq1742 -- superposition 1742,4186
  have eq4303 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X4 ◇ X3)) ◇ ((X2 ◇ X5) ◇ (X4 ◇ X5))) = (X0 ◇ ((X2 ◇ X3) ◇ X1)) := superpose eq4186 eq68 -- superposition 68,4186
  have eq4339 (X0 X1 X2 X3 : G) : (X0 ◇ (X2 ◇ (((X0 ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3))) = (((X0 ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1))) ◇ (X2 ◇ (X0 ◇ X3))) := superpose eq4186 eq3345 -- superposition 3345,4186
  have eq4348 (X0 X1 X2 X3 : G) : (X0 ◇ (X2 ◇ (((X0 ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3))) = (((X0 ◇ X0) ◇ (X0 ◇ ((X0 ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1))) ◇ (X2 ◇ (X0 ◇ X3))) := superpose eq3339 eq4339 -- forward demodulation 4339,3339
  have eq4376 (X0 X1 X2 X3 : G) : (X0 ◇ (X2 ◇ (((X0 ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3))) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X3))) := superpose eq4186 eq4348 -- forward demodulation 4348,4186
  have eq4390 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X3))) = (X0 ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X0 ◇ ((X0 ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1))) ◇ X3))) := superpose eq3339 eq4376 -- forward demodulation 4376,3339
  have eq4399 (X0 X2 X3 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X3))) = (X0 ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3))) := superpose eq4186 eq4390 -- forward demodulation 4390,4186
  have eq4585 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ (X2 ◇ X0)) ◇ X0) = ((X1 ◇ X4) ◇ ((X0 ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))) ◇ X4)) := superpose eq4244 eq34 -- superposition 34,4244
  have eq4619 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((X2 ◇ X3) ◇ ((X0 ◇ ((X0 ◇ X4) ◇ (X5 ◇ X4))) ◇ X3))) = (X1 ◇ ((X2 ◇ (X5 ◇ X0)) ◇ X0)) := superpose eq4244 eq588 -- superposition 588,4244
  have eq4792 (X0 X1 X2 : G) : (((X0 ◇ ((X0 ◇ (X0 ◇ X0)) ◇ X1)) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2))) = X0 := superpose eq4275 eq94 -- superposition 94,4275
  have eq4811 (X0 X1 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ ((X0 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X1)) := superpose eq4275 eq2029 -- superposition 2029,4275
  have eq4812 (X0 X1 : G) : (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = (X0 ◇ ((X0 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq4275 eq1742 -- superposition 1742,4275
  have eq4851 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X1) ◇ (X4 ◇ X3)) ◇ ((X2 ◇ X5) ◇ (X4 ◇ X5))) = ((X0 ◇ X0) ◇ ((X2 ◇ X3) ◇ ((X0 ◇ (X0 ◇ X0)) ◇ X1))) := superpose eq4275 eq68 -- superposition 68,4275
  have eq4917 (X0 X1 : G) : (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = (X0 ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq4276 eq4812 -- forward demodulation 4812,4276
  have eq4918 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) := superpose eq4585 eq4811 -- forward demodulation 4811,4585
  have eq4928 (X0 X1 X2 : G) : (((X0 ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2))) = X0 := superpose eq3337 eq4792 -- forward demodulation 4792,3337
  have eq4953 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ (X0 ◇ X0)) ◇ X0) := superpose eq4276 eq4918 -- forward demodulation 4918,4276
  have eq4957 (X0 X1 : G) : (X0 ◇ ((X1 ◇ (X0 ◇ X0)) ◇ X1)) = X0 := superpose eq4303 eq4928 -- forward demodulation 4928,4303
  have eq5014 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq4953 eq4275 -- superposition 4275,4953
  have eq5031 (X0 X1 X2 : G) : (((X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2) ◇ (X0 ◇ X2)) = (X1 ◇ ((X0 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq4953 eq1863 -- superposition 1863,4953
  have eq5032 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X1)))) := superpose eq4953 eq9 -- superposition 9,4953
  have eq5053 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ (X0 ◇ X0)) ◇ (X3 ◇ X2)) ◇ ((X1 ◇ X4) ◇ (X3 ◇ X4))) = ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X0)) := superpose eq4953 eq68 -- superposition 68,4953
  have eq5059 (X0 X1 X2 X3 : G) : ((X0 ◇ (X0 ◇ X0)) ◇ X1) = (((X2 ◇ X2) ◇ ((X2 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X1 ◇ X3) ◇ (X2 ◇ X3))) := superpose eq4953 eq99 -- superposition 99,4953
  have eq5061 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ (X0 ◇ X0))) = (((X2 ◇ X2) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X0))) := superpose eq4953 eq99 -- superposition 99,4953
  have eq5065 (X0 X1 X2 X3 : G) : (X0 ◇ (X0 ◇ X0)) = ((((X0 ◇ (X0 ◇ X0)) ◇ (X1 ◇ X2)) ◇ (((X0 ◇ (X0 ◇ X0)) ◇ X3) ◇ (X1 ◇ X3))) ◇ ((X2 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq4953 eq130 -- superposition 130,4953
  have eq5075 (X0 X1 X2 X3 : G) : (X1 ◇ (((X0 ◇ (X0 ◇ X0)) ◇ X3) ◇ (X2 ◇ X3))) = (X1 ◇ ((X0 ◇ X0) ◇ (X2 ◇ X0))) := superpose eq4953 eq588 -- superposition 588,4953
  have eq5108 (X0 X1 X2 : G) : (X0 ◇ (X0 ◇ X0)) = ((((X0 ◇ (X0 ◇ X0)) ◇ (X1 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X0))) ◇ ((X2 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq5075 eq5065 -- forward demodulation 5065,5075
  have eq5111 (X0 X1 : G) : (X1 ◇ X0) = (X1 ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq99 eq5061 -- forward demodulation 5061,99
  have eq5113 (X0 X1 : G) : (X0 ◇ X1) = ((X0 ◇ (X0 ◇ X0)) ◇ X1) := superpose eq99 eq5059 -- forward demodulation 5059,99
  have eq5126 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((X0 ◇ ((X0 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1))) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X1)))) := superpose eq4399 eq5032 -- forward demodulation 5032,4399
  have eq5127 (X0 X1 X2 : G) : (X1 ◇ (X0 ◇ (X0 ◇ X0))) = (((X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2) ◇ (X0 ◇ X2)) := superpose eq4276 eq5031 -- forward demodulation 5031,4276
  have eq5142 (X0 X2 : G) : (X0 ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ ((X0 ◇ X2) ◇ X0)) ◇ ((X2 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq5053 eq5108 -- forward demodulation 5108,5053
  have eq5153 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ ((X0 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1))) ◇ (X0 ◇ X1)))) := superpose eq3345 eq5126 -- forward demodulation 5126,3345
  have eq5154 (X0 X1 X2 : G) : (X1 ◇ (X0 ◇ (X0 ◇ X0))) = (((X1 ◇ (X0 ◇ X0)) ◇ X2) ◇ (X0 ◇ X2)) := superpose eq5014 eq5127 -- forward demodulation 5127,5014
  have eq5161 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq6 eq5142 -- forward demodulation 5142,6
  have eq5171 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ X0)) := superpose eq4619 eq5153 -- forward demodulation 5153,4619
  have eq5172 (X0 X1 X2 : G) : (X1 ◇ X0) = (((X1 ◇ (X0 ◇ X0)) ◇ X2) ◇ (X0 ◇ X2)) := superpose eq5111 eq5154 -- forward demodulation 5154,5111
  have eq5181 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((X0 ◇ X0) ◇ (X0 ◇ X1)) := superpose eq4233 eq5171 -- forward demodulation 5171,4233
  have eq5200 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X3) ◇ X4) = (((X0 ◇ X3) ◇ X4) ◇ (((X0 ◇ X1) ◇ X2) ◇ ((X0 ◇ X1) ◇ X2))) := superpose eq454 eq5161 -- superposition 5161,454
  have eq5227 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq5161 eq4275 -- superposition 4275,5161
  have eq5235 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = (X0 ◇ (X2 ◇ (X0 ◇ X0))) := superpose eq5161 eq34 -- superposition 34,5161
  have eq5263 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X3) ◇ X4) ◇ ((X0 ◇ X3) ◇ X4)) = (((X1 ◇ (X0 ◇ X0)) ◇ X2) ◇ (X0 ◇ X2)) := superpose eq5161 eq454 -- superposition 454,5161
  have eq5267 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ (X0 ◇ X0))) = (X2 ◇ ((X1 ◇ X0) ◇ (((X1 ◇ X1) ◇ X3) ◇ (X2 ◇ X3)))) := superpose eq5161 eq555 -- superposition 555,5161
  have eq5273 (X0 X1 X2 X3 : G) : (((X0 ◇ X3) ◇ (X1 ◇ X3)) ◇ X2) = ((X0 ◇ (X1 ◇ (X0 ◇ X0))) ◇ X2) := superpose eq5161 eq589 -- superposition 589,5161
  have eq5279 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ (X0 ◇ X0)) ◇ X0) = (X1 ◇ ((X0 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3))) := superpose eq5161 eq1863 -- superposition 1863,5161
  have eq5284 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ ((X0 ◇ X0) ◇ X2))) = ((X0 ◇ X0) ◇ (X1 ◇ (X0 ◇ X2))) := superpose eq5161 eq3345 -- superposition 3345,5161
  have eq5324 (X0 X1 X2 X3 : G) : (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3)) = (X2 ◇ ((X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq5161 eq1863 -- superposition 1863,5161
  have eq5333 (X0 X1 X2 X3 : G) : (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3)) = (X2 ◇ ((X0 ◇ (X0 ◇ (X0 ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq4917 eq5324 -- forward demodulation 5324,4917
  have eq5357 (X0 X1 X3 X4 : G) : (X1 ◇ X0) = (((X1 ◇ X3) ◇ X4) ◇ ((X0 ◇ X3) ◇ X4)) := superpose eq5172 eq5263 -- forward demodulation 5263,5172
  have eq5377 (X0 X1 X3 X4 : G) : ((X0 ◇ X3) ◇ X4) = (((X0 ◇ X3) ◇ X4) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq5227 eq5200 -- forward demodulation 5200,5227
  have eq5382 (X0 X1 X2 X3 : G) : (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3)) = (X2 ◇ ((X0 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq5111 eq5333 -- forward demodulation 5333,5111
  have eq5405 (X0 X3 X4 : G) : ((X0 ◇ X3) ◇ X4) = (((X0 ◇ X3) ◇ X4) ◇ (X0 ◇ X0)) := superpose eq5227 eq5377 -- forward demodulation 5377,5227
  have eq5410 (X0 X1 X2 X3 : G) : (X2 ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1))) = (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3)) := superpose eq5113 eq5382 -- forward demodulation 5382,5113
  have eq5446 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X3) ◇ X4) = (((X0 ◇ X3) ◇ X4) ◇ ((X5 ◇ (((X0 ◇ X1) ◇ X2) ◇ ((X0 ◇ X1) ◇ X2))) ◇ X5)) := superpose eq454 eq4957 -- superposition 4957,454
  have eq5482 (X0 X1 X2 X3 : G) : (X1 ◇ X3) = ((X1 ◇ X3) ◇ ((X0 ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2))) ◇ X0)) := superpose eq588 eq4957 -- superposition 4957,588
  have eq5521 (X0 X1 : G) : (((X0 ◇ X0) ◇ X1) ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0)))) := superpose eq4957 eq3345 -- superposition 3345,4957
  have eq5635 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X2 ◇ (X0 ◇ X1))) = ((X0 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X3 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ X3)))) := superpose eq4957 eq3345 -- superposition 3345,4957
  have eq5668 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X2 ◇ (X0 ◇ X1))) = ((X0 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X3 ◇ (X0 ◇ X0)) ◇ X3)))) := superpose eq5227 eq5635 -- forward demodulation 5635,5227
  have eq5733 (X0 X1 : G) : (((X0 ◇ X0) ◇ X1) ◇ X0) = ((X0 ◇ (X0 ◇ (X0 ◇ X0))) ◇ (X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0)))) := superpose eq5273 eq5521 -- forward demodulation 5521,5273
  have eq5751 (X0 X1 X3 : G) : (X1 ◇ X3) = ((X1 ◇ X3) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ X0)) := superpose eq5227 eq5482 -- forward demodulation 5482,5227
  have eq5773 (X0 X3 X4 X5 : G) : ((X0 ◇ X3) ◇ X4) = (((X0 ◇ X3) ◇ X4) ◇ ((X5 ◇ (X0 ◇ X0)) ◇ X5)) := superpose eq5357 eq5446 -- forward demodulation 5446,5357
  have eq5787 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X3 ◇ (X0 ◇ X0)) ◇ X3)))) = (X0 ◇ (X2 ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq5284 eq5668 -- forward demodulation 5668,5284
  have eq5822 (X0 X1 : G) : (((X0 ◇ X0) ◇ X1) ◇ X0) = ((X0 ◇ (X0 ◇ (X0 ◇ X0))) ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq5405 eq5733 -- forward demodulation 5733,5405
  have eq5853 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) = (X0 ◇ (X2 ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq5751 eq5787 -- forward demodulation 5787,5751
  have eq5875 (X0 X1 : G) : (((X0 ◇ X0) ◇ X1) ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ ((X0 ◇ (X0 ◇ (X0 ◇ X0))) ◇ X1))) := superpose eq3345 eq5822 -- forward demodulation 5822,3345
  have eq5906 (X0 X1 : G) : (((X0 ◇ X0) ◇ X1) ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq5111 eq5875 -- forward demodulation 5875,5111
  have eq5933 (X0 X1 X2 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2)))) = ((X0 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2)))) ◇ (X0 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2))))) := superpose eq555 eq5014 -- superposition 5014,555
  have eq6011 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X1)) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))))) := superpose eq5014 eq9 -- superposition 9,5014
  have eq6036 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((X0 ◇ X0) ◇ X2))) = X1 := superpose eq5014 eq6 -- superposition 6,5014
  have eq6044 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) = ((X0 ◇ X0) ◇ (X2 ◇ (X0 ◇ X0))) := superpose eq5014 eq34 -- superposition 34,5014
  have eq6128 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) = (X0 ◇ (X2 ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq5853 eq6044 -- forward demodulation 6044,5853
  have eq6134 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ (X0 ◇ X0)) ◇ X0))) = X1 := superpose eq4851 eq6036 -- forward demodulation 6036,4851
  have eq6152 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X1))))) := superpose eq5853 eq6011 -- forward demodulation 6011,5853
  have eq6205 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (X0 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2)))) := superpose eq5181 eq5933 -- forward demodulation 5933,5181
  have eq6221 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq5773 eq6134 -- forward demodulation 6134,5773
  have eq6229 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X1))))) := superpose eq5284 eq6152 -- forward demodulation 6152,5284
  have eq6252 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (X1 ◇ (X1 ◇ (X1 ◇ X1))) := superpose eq5267 eq6205 -- forward demodulation 6205,5267
  have eq6267 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1))))) := superpose eq5227 eq6229 -- forward demodulation 6229,5227
  have eq6275 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq5111 eq6252 -- forward demodulation 6252,5111
  have eq6281 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq6221 eq6267 -- forward demodulation 6267,6221
  have eq6283 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq5235 eq6275 -- forward demodulation 6275,5235
  have eq6288 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((X0 ◇ X0) ◇ ((X0 ◇ X1) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X0)))) := superpose eq5410 eq6281 -- forward demodulation 6281,5410
  have eq6290 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq5111 eq6283 -- forward demodulation 6283,5111
  have eq6292 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((X0 ◇ X0) ◇ (X0 ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X1)))) := superpose eq5853 eq6288 -- forward demodulation 6288,5853
  have eq6295 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((X0 ◇ X0) ◇ (X0 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)))) := superpose eq5227 eq6292 -- forward demodulation 6292,5227
  have eq6297 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X0) := superpose eq5906 eq6295 -- forward demodulation 6295,5906
  have eq6299 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq6221 eq6297 -- forward demodulation 6297,6221
  have eq6504 (X0 X1 X2 : G) : ((X1 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X2) = X1 := superpose eq6290 eq4186 -- superposition 4186,6290
  have eq6509 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq6290 eq5161 -- superposition 5161,6290
  have eq6552 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((X2 ◇ X4) ◇ (X3 ◇ X4))) = (X1 ◇ ((X0 ◇ X0) ◇ (X3 ◇ X2))) := superpose eq6290 eq588 -- superposition 588,6290
  have eq6560 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ X2) ◇ (X3 ◇ X2)) = (X1 ◇ ((X3 ◇ X4) ◇ (((X3 ◇ X3) ◇ X1) ◇ X4))) := superpose eq6290 eq1863 -- superposition 1863,6290
  have eq6588 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ X3) ◇ (X4 ◇ X3)) = ((X0 ◇ X0) ◇ (X4 ◇ (X1 ◇ X2))) := superpose eq6290 eq63 -- superposition 63,6290
  have eq6608 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X2) ◇ (X3 ◇ X2)) = (X4 ◇ ((X3 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X4 ◇ (X3 ◇ X3))))) := superpose eq6290 eq555 -- superposition 555,6290
  have eq6687 (X0 X1 X3 X4 : G) : (X1 ◇ X3) = (X4 ◇ ((X3 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X4 ◇ (X3 ◇ X3))))) := superpose eq6299 eq6608 -- forward demodulation 6608,6299
  have eq6704 (X0 X1 X2 X4 : G) : ((X1 ◇ X2) ◇ X4) = ((X0 ◇ X0) ◇ (X4 ◇ (X1 ◇ X2))) := superpose eq6299 eq6588 -- forward demodulation 6588,6299
  have eq6725 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X2) ◇ (X3 ◇ X2)) = (((X1 ◇ X1) ◇ (X3 ◇ X3)) ◇ X3) := superpose eq5279 eq6560 -- forward demodulation 6560,5279
  have eq6733 (X0 X1 X2 X3 : G) : (X1 ◇ (X2 ◇ X3)) = (X1 ◇ ((X0 ◇ X0) ◇ (X3 ◇ X2))) := superpose eq6299 eq6552 -- forward demodulation 6552,6299
  have eq6972 (X0 X1 X3 X4 : G) : (X1 ◇ X3) = (X4 ◇ ((X3 ◇ X1) ◇ ((X0 ◇ X0) ◇ X4))) := superpose eq6509 eq6687 -- forward demodulation 6687,6509
  have eq6998 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X3) = (((X0 ◇ X0) ◇ X2) ◇ (X3 ◇ X2)) := superpose eq6509 eq6725 -- forward demodulation 6725,6509
  have eq7173 (X0 X1 X3 : G) : ((X0 ◇ X0) ◇ X3) = ((X1 ◇ X1) ◇ X3) := superpose eq6299 eq6998 -- forward demodulation 6998,6299
  have eq12057 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X2) ◇ ((X3 ◇ X4) ◇ X2)) = ((X1 ◇ ((X5 ◇ X5) ◇ X4)) ◇ ((X3 ◇ ((X5 ◇ X5) ◇ X0)) ◇ X0)) := superpose eq6221 eq68 -- superposition 68,6221
  have eq12149 (X1 X2 X3 X4 X5 : G) : ((X1 ◇ X2) ◇ ((X3 ◇ X4) ◇ X2)) = ((X1 ◇ ((X5 ◇ X5) ◇ X4)) ◇ X3) := superpose eq6504 eq12057 -- forward demodulation 12057,6504
  have eq12302 (X1 X3 X4 X5 : G) : (X1 ◇ (X3 ◇ X4)) = ((X1 ◇ ((X5 ◇ X5) ◇ X4)) ◇ X3) := superpose eq6299 eq12149 -- forward demodulation 12149,6299
  have eq12492 (X0 X1 X2 X3 : G) : ((((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X1) ◇ X2) ◇ X3) = ((X0 ◇ X0) ◇ (X3 ◇ ((X0 ◇ X1) ◇ X2))) := superpose eq2029 eq6299 -- superposition 6299,2029
  have eq12531 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((X2 ◇ X3) ◇ X0))) = ((X1 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4))) ◇ X0) := superpose eq6 eq6299 -- superposition 6299,6
  have eq12993 (X0 X1 X2 X3 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((X2 ◇ X3) ◇ X0))) = ((X1 ◇ (X3 ◇ X2)) ◇ X0) := superpose eq6299 eq12531 -- forward demodulation 12531,6299
  have eq13023 (X0 X1 X2 X3 : G) : (((X0 ◇ X1) ◇ X2) ◇ X3) = ((((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X1) ◇ X2) ◇ X3) := superpose eq6704 eq12492 -- forward demodulation 12492,6704
  have eq13160 (X0 X1 X2 X3 : G) : ((X1 ◇ (X3 ◇ X2)) ◇ X0) = (X1 ◇ (X0 ◇ (X2 ◇ X3))) := superpose eq6733 eq12993 -- forward demodulation 12993,6733
  have eq13177 (X0 X1 X2 X3 : G) : (((X0 ◇ X1) ◇ X2) ◇ X3) = (((X0 ◇ (X1 ◇ (X0 ◇ X0))) ◇ X2) ◇ X3) := superpose eq12302 eq13023 -- forward demodulation 13023,12302
  have eq13248 (X0 X1 X2 X3 : G) : (((X0 ◇ X1) ◇ X2) ◇ X3) = ((X0 ◇ (X2 ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3) := superpose eq13160 eq13177 -- forward demodulation 13177,13160
  have eq13276 (X0 X1 X2 X3 : G) : (((X0 ◇ X1) ◇ X2) ◇ X3) = (X0 ◇ (X3 ◇ (((X0 ◇ X0) ◇ X1) ◇ X2))) := superpose eq13160 eq13248 -- forward demodulation 13248,13160
  have eq16563 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq7173 eq7 -- superposition 7,7173
  have eq16816 (X0 : G) : sK0 ≠ (((sK1 ◇ sK1) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK0) ◇ sK2)) := superpose eq13276 eq16563 -- forward demodulation 16563,13276
  have eq17283 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq6128 eq16816 -- forward demodulation 16816,6128
  have eq17644 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq6972 eq17283 -- forward demodulation 17283,6972
  subsumption eq17644 eq6509

theorem Equation42323216_implies_Equation102747350 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation102747350 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation102751108 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation102751108 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation102755257_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation102755257 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) ◇ ((X3 ◇ X1) ◇ (X2 ◇ X1))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X0 ◇ X5)) ◇ ((((X4 ◇ X2) ◇ (X3 ◇ X2)) ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0)) ◇ X1))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X2) ◇ (X3 ◇ X2)) = (((X1 ◇ X1) ◇ X0) ◇ ((((X3 ◇ X4) ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 : G) : (X0 ◇ (X0 ◇ X1)) = ((X0 ◇ X1) ◇ (((X0 ◇ X1) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X1 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))))) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X2) ◇ (X3 ◇ X2)) ◇ ((X1 ◇ X2) ◇ (X3 ◇ X2))) ◇ ((X4 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X1) ◇ X0))) ◇ X5)) ◇ (X0 ◇ (X4 ◇ ((X1 ◇ X2) ◇ (X3 ◇ X2))))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq19 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X2) ◇ (X1 ◇ X2)) = (((((X3 ◇ X1) ◇ (X4 ◇ X1)) ◇ ((X3 ◇ X1) ◇ (X4 ◇ X1))) ◇ ((X4 ◇ X3) ◇ X0)) ◇ (X0 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X1) ◇ (X4 ◇ X1))))) := superpose eq6 eq9 -- superposition 9,6
  have eq24 (X0 X1 X2 X3 X4 X5 : G) : ((((X2 ◇ X0) ◇ X5) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) = (((X3 ◇ X3) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) ◇ ((X5 ◇ X3) ◇ ((X4 ◇ X4) ◇ X3))) := superpose eq9 eq6 -- superposition 6,9
  have eq25 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X3) = (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X3 ◇ (X3 ◇ X3)) ◇ (((X2 ◇ X0) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)))) := superpose eq9 eq6 -- superposition 6,9
  have eq28 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X3 ◇ X3) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ X6)) ◇ ((((((X2 ◇ X0) ◇ X5) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)) ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ X3))) = X6 := superpose eq9 eq6 -- superposition 6,9
  have eq56 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ X2) ◇ (X3 ◇ X2)) ◇ ((X1 ◇ X2) ◇ (X3 ◇ X2))) ◇ (X0 ◇ X4)) ◇ ((((X1 ◇ X2) ◇ (X3 ◇ X2)) ◇ ((X1 ◇ X2) ◇ (X3 ◇ X2))) ◇ X0)) = X4 := superpose eq6 eq8 -- superposition 8,6
  have eq81 (X0 X1 X2 : G) : (((X0 ◇ X1) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X1 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) = (((X2 ◇ X2) ◇ (X0 ◇ (X0 ◇ X1))) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2))) := superpose eq10 eq6 -- superposition 6,10
  have eq94 (X0 X1 X2 X3 X4 : G) : (((((X0 ◇ X1) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X1 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) ◇ X2) ◇ ((X0 ◇ X1) ◇ X2)) = (((X3 ◇ X3) ◇ X4) ◇ ((((X0 ◇ (X0 ◇ X1)) ◇ X4) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3))) := superpose eq10 eq9 -- superposition 9,10
  have eq95 (X0 X1 X2 : G) : (((((X0 ◇ X1) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X1 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) ◇ X2) ◇ ((X0 ◇ X1) ◇ X2)) = (((X0 ◇ X1) ◇ X2) ◇ (X0 ◇ X2)) := superpose eq9 eq94 -- forward demodulation 94,9
  have eq119 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X3) ◇ (X0 ◇ X3)) ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3))) ◇ ((X0 ◇ X1) ◇ X2)) ◇ (X2 ◇ ((X4 ◇ X4) ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3))))) = ((((X5 ◇ X6) ◇ (X7 ◇ X6)) ◇ X4) ◇ (((X6 ◇ X6) ◇ ((X7 ◇ X5) ◇ (X3 ◇ X3))) ◇ X4)) := superpose eq8 eq11 -- superposition 11,8
  have eq120 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X2 ◇ X0) ◇ ((X4 ◇ X4) ◇ ((X5 ◇ X3) ◇ X7))) ◇ X6) ◇ ((X1 ◇ X1) ◇ X6)) = (((((X3 ◇ X4) ◇ (X5 ◇ X4)) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) ◇ (X7 ◇ ((X6 ◇ X6) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))))) := superpose eq9 eq11 -- superposition 11,9
  have eq164 (X3 X4 X5 X6 X7 : G) : ((X3 ◇ X4) ◇ (X3 ◇ X4)) = ((((X5 ◇ X6) ◇ (X7 ◇ X6)) ◇ X4) ◇ (((X6 ◇ X6) ◇ ((X7 ◇ X5) ◇ (X3 ◇ X3))) ◇ X4)) := superpose eq19 eq119 -- forward demodulation 119,19
  have eq641 (X0 X1 X2 : G) : (X0 ◇ X2) = ((((X0 ◇ (X1 ◇ X1)) ◇ X2) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) := superpose eq24 eq6 -- superposition 6,24
  have eq764 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X3) = (((X0 ◇ X3) ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ (X2 ◇ X1))) := superpose eq6 eq641 -- superposition 641,6
  have eq804 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ (X2 ◇ X2)) ◇ X1)) ◇ X3)) ◇ (X0 ◇ X1)) = X3 := superpose eq641 eq6 -- superposition 6,641
  have eq1155 (X0 X1 X2 X3 : G) : ((X0 ◇ (X1 ◇ X2)) ◇ (X0 ◇ (X1 ◇ X2))) = ((((((X1 ◇ (X3 ◇ X3)) ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X0)) := superpose eq804 eq164 -- superposition 164,804
  have eq1208 (X0 X1 X2 : G) : ((X0 ◇ (X1 ◇ X2)) ◇ (X0 ◇ (X1 ◇ X2))) = (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X0)) := superpose eq641 eq1155 -- forward demodulation 1155,641
  have eq1364 (X0 X1 : G) : ((X1 ◇ X0) ◇ (X1 ◇ X0)) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq11 eq1208 -- superposition 1208,11
  have eq3008 (X0 X3 X4 : G) : (((X0 ◇ X0) ◇ (X3 ◇ X4)) ◇ ((X0 ◇ X0) ◇ X3)) = X4 := superpose eq28 eq56 -- superposition 56,28
  have eq3152 (X0 X1 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X0)) = X0 := superpose eq1364 eq3008 -- superposition 3008,1364
  have eq3196 (X0 : G) : (X0 ◇ ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq3008 eq6 -- superposition 6,3008
  have eq3497 (X0 X1 : G) : ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) = (((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) := superpose eq3196 eq3008 -- superposition 3008,3196
  have eq3701 (X0 X1 : G) : (X0 ◇ ((X1 ◇ (X0 ◇ X1)) ◇ (X1 ◇ (X0 ◇ X1)))) = X0 := superpose eq3152 eq6 -- superposition 6,3152
  have eq4091 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = (X2 ◇ ((X2 ◇ X0) ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq19 eq6 -- superposition 6,19
  have eq4203 (X0 X1 X2 : G) : ((X2 ◇ X1) ◇ (X2 ◇ X1)) = (((X0 ◇ (X2 ◇ X2)) ◇ X1) ◇ (X0 ◇ X1)) := superpose eq641 eq4091 -- superposition 4091,641
  have eq4229 (X0 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) := superpose eq4091 eq3196 -- superposition 3196,4091
  have eq4235 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq3497 eq4229 -- forward demodulation 4229,3497
  have eq4608 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq4235 eq3196 -- superposition 3196,4235
  have eq4626 (X0 X1 : G) : (X0 ◇ (X0 ◇ X0)) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X1))) := superpose eq4235 eq6 -- superposition 6,4235
  have eq5032 (X0 X1 : G) : ((X0 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X1))) := superpose eq4608 eq81 -- superposition 81,4608
  have eq5033 (X0 X1 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = ((((X0 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X1) ◇ (X0 ◇ X1)) := superpose eq4608 eq95 -- superposition 95,4608
  have eq5041 (X0 X1 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) := superpose eq4608 eq3008 -- superposition 3008,4608
  have eq5044 (X0 X1 : G) : (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = (X0 ◇ (X0 ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0)))) := superpose eq4608 eq4091 -- superposition 4091,4608
  have eq5048 (X0 X1 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = (((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X1) ◇ (X0 ◇ X1)) := superpose eq4608 eq5033 -- forward demodulation 5033,4608
  have eq5049 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = ((X0 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq4626 eq5032 -- forward demodulation 5032,4626
  have eq5069 (X0 X1 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq4203 eq5048 -- forward demodulation 5048,4203
  have eq5070 (X0 : G) : (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq4608 eq5049 -- forward demodulation 5049,4608
  have eq5074 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq5041 eq5069 -- forward demodulation 5069,5041
  have eq5336 (X0 X1 : G) : (X0 ◇ X1) = (((X0 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq5070 eq641 -- superposition 641,5070
  have eq5343 (X0 X1 : G) : (X0 ◇ X1) = (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X1) := superpose eq764 eq5336 -- forward demodulation 5336,764
  have eq5731 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X1)) = (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq1364 eq5074 -- superposition 5074,1364
  have eq5741 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ (X1 ◇ (X0 ◇ X0))) := superpose eq5074 eq641 -- superposition 641,5074
  have eq5768 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq5074 eq1364 -- superposition 1364,5074
  have eq5790 (X0 X1 : G) : (X0 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) = X0 := superpose eq5074 eq3701 -- superposition 3701,5074
  have eq5798 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ (X2 ◇ X0)) ◇ (X3 ◇ (X2 ◇ X0))) = (((X4 ◇ X4) ◇ X5) ◇ ((((X3 ◇ X1) ◇ X5) ◇ X4) ◇ ((X0 ◇ X0) ◇ X4))) := superpose eq5074 eq9 -- superposition 9,5074
  have eq5814 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq5074 eq4608 -- superposition 4608,5074
  have eq5822 (X0 X1 X2 : G) : (X2 ◇ X0) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0))) := superpose eq5074 eq3008 -- superposition 3008,5074
  have eq5841 (X0 X1 X2 X3 : G) : ((X1 ◇ (X2 ◇ X0)) ◇ (X3 ◇ (X2 ◇ X0))) = ((X1 ◇ X0) ◇ (X3 ◇ X0)) := superpose eq9 eq5798 -- forward demodulation 5798,9
  have eq5843 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq5074 eq5790 -- forward demodulation 5790,5074
  have eq5874 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq5822 eq5731 -- forward demodulation 5731,5822
  have eq5907 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq5843 eq5874 -- forward demodulation 5874,5843
  have eq6529 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = (((X2 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X2 ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2)))) := superpose eq5907 eq25 -- superposition 25,5907
  have eq6531 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ (X3 ◇ X3)) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) = (((X5 ◇ X5) ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4))) ◇ (X0 ◇ X0)) := superpose eq5907 eq24 -- superposition 24,5907
  have eq6538 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X1)) = X1 := superpose eq5907 eq3152 -- superposition 3152,5907
  have eq6568 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq5907 eq7 -- superposition 7,5907
  have eq6572 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X2) ◇ (X3 ◇ X2)) = (((X0 ◇ X0) ◇ X5) ◇ ((((X3 ◇ X1) ◇ X5) ◇ X4) ◇ ((X2 ◇ X2) ◇ X4))) := superpose eq5907 eq9 -- superposition 9,5907
  have eq6580 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = ((((X1 ◇ (X3 ◇ X3)) ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)) := superpose eq5907 eq641 -- superposition 641,5907
  have eq6598 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X0))) = X3 := superpose eq5907 eq6 -- superposition 6,5907
  have eq6639 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X2 ◇ X1)) = X3 := superpose eq5843 eq6598 -- forward demodulation 6598,5843
  have eq6648 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = (((X1 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)) := superpose eq5843 eq6580 -- forward demodulation 6580,5843
  have eq6683 (X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4))) = ((((X1 ◇ X2) ◇ (X3 ◇ X3)) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) := superpose eq5843 eq6531 -- forward demodulation 6531,5843
  have eq6685 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = (((X2 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2))) := superpose eq5841 eq6529 -- forward demodulation 6529,5841
  have eq6824 (X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4))) = ((X1 ◇ X2) ◇ (X3 ◇ X3)) := superpose eq6648 eq6683 -- forward demodulation 6683,6648
  have eq6825 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = ((X0 ◇ X0) ◇ X2) := superpose eq6538 eq6685 -- forward demodulation 6685,6538
  have eq6880 (X1 X2 X4 X5 : G) : (X1 ◇ X2) = ((X5 ◇ X5) ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4))) := superpose eq5843 eq6824 -- forward demodulation 6824,5843
  have eq11524 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = ((X0 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X1)) := superpose eq6538 eq641 -- superposition 641,6538
  have eq11548 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = ((X0 ◇ X1) ◇ ((X2 ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2)))) ◇ X1)) := superpose eq5044 eq11524 -- forward demodulation 11524,5044
  have eq11600 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = ((X0 ◇ X1) ◇ ((X2 ◇ (X2 ◇ (X0 ◇ X0))) ◇ X1)) := superpose eq5768 eq11548 -- forward demodulation 11548,5768
  have eq11613 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq5741 eq11600 -- forward demodulation 11600,5741
  have eq11617 (X0 X1 : G) : ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X0 := superpose eq6538 eq11613 -- forward demodulation 11613,6538
  have eq13212 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq6825 eq6568 -- superposition 6568,6825
  have eq13226 (X0 X1 X2 : G) : (X2 ◇ (X1 ◇ X1)) = ((X2 ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq6825 eq5814 -- superposition 5814,6825
  have eq13274 (X0 X1 X2 : G) : (X2 ◇ (X1 ◇ X1)) = ((X2 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq5841 eq13226 -- forward demodulation 13226,5841
  have eq13382 (X0 X1 X2 : G) : ((X2 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X2 := superpose eq5843 eq13274 -- forward demodulation 13274,5843
  have eq13800 (X0 X1 X2 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X1 := superpose eq6538 eq11617 -- superposition 11617,6538
  have eq14631 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ ((X3 ◇ X3) ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq3008 eq13382 -- superposition 13382,3008
  have eq14644 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) = (X0 ◇ ((X4 ◇ X4) ◇ ((X3 ◇ X1) ◇ (X2 ◇ X1)))) := superpose eq6 eq13382 -- superposition 13382,6
  have eq14834 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) = (X0 ◇ (X2 ◇ X3)) := superpose eq6880 eq14644 -- forward demodulation 14644,6880
  have eq14842 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq6538 eq14631 -- forward demodulation 14631,6538
  have eq15131 (X0 X1 X2 X3 : G) : ((X0 ◇ (X1 ◇ X2)) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))) = X0 := superpose eq14842 eq6 -- superposition 6,14842
  have eq15160 (X0 X1 X2 : G) : ((X2 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X2 := superpose eq14842 eq13800 -- superposition 13800,14842
  have eq15354 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) = (X0 ◇ ((X2 ◇ X1) ◇ (X3 ◇ X1))) := superpose eq6 eq15160 -- superposition 15160,6
  have eq15486 (X0 X1 X2 X3 : G) : (X0 ◇ (X2 ◇ X3)) = (X0 ◇ ((X2 ◇ X1) ◇ (X3 ◇ X1))) := superpose eq14834 eq15354 -- forward demodulation 15354,14834
  have eq16130 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ sK1) ◇ sK2))) := superpose eq5343 eq13212 -- superposition 13212,5343
  have eq16157 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ ((X0 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ sK1))) := superpose eq15486 eq16130 -- forward demodulation 16130,15486
  have eq16183 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ sK1))) := superpose eq4091 eq16157 -- forward demodulation 16157,4091
  have eq16188 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq5074 eq16183 -- forward demodulation 16183,5074
  have eq17342 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X0) ◇ ((((X3 ◇ X4) ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1))) = (X4 ◇ X3) := superpose eq6639 eq6 -- superposition 6,6639
  have eq17377 (X2 X3 X4 : G) : ((X4 ◇ X2) ◇ (X3 ◇ X2)) = (X4 ◇ X3) := superpose eq6572 eq17342 -- forward demodulation 17342,6572
  have eq17613 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ X0) = (X1 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X2))) := superpose eq13800 eq17377 -- superposition 17377,13800
  have eq17640 (X0 X1 X2 X3 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ X0) = (X1 ◇ (X0 ◇ (X3 ◇ X2))) := superpose eq15160 eq17377 -- superposition 17377,15160
  have eq18051 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1)))))) ◇ (X2 ◇ X1)) ◇ (((X2 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X2 ◇ X1))) ◇ sK0) ◇ ((X3 ◇ X3) ◇ sK1))) := superpose eq120 eq16188 -- superposition 16188,120
  have eq18054 (X0 X1 X2 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((((((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1)))))) ◇ (X2 ◇ X1)) ◇ (((X2 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X2 ◇ X1))) ◇ sK0)) := superpose eq17613 eq18051 -- forward demodulation 18051,17613
  have eq18058 (X0 X1 X2 : G) : sK0 ≠ (sK0 ◇ (((((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1)))))) ◇ (X2 ◇ X1)) ◇ (((X2 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X2 ◇ X1)))) := superpose eq14834 eq18054 -- forward demodulation 18054,14834
  have eq18062 (X0 X1 X2 : G) : sK0 ≠ (sK0 ◇ ((((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1)))))) ◇ ((X2 ◇ X1) ◇ (X2 ◇ X1)))) := superpose eq15486 eq18058 -- forward demodulation 18058,15486
  have eq18066 (X0 X1 X2 : G) : sK0 ≠ (sK0 ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ (((X2 ◇ X1) ◇ (X2 ◇ X1)) ◇ (((X2 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1)))) ◇ (X1 ◇ X1))))) := superpose eq17640 eq18062 -- forward demodulation 18062,17640
  have eq18070 (X0 X1 X2 : G) : sK0 ≠ ((sK0 ◇ (((X2 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1)))) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) := superpose eq17613 eq18066 -- forward demodulation 18066,17613
  have eq18074 (X0 X1 X2 : G) : sK0 ≠ (sK0 ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))))))) := superpose eq17640 eq18070 -- forward demodulation 18070,17640
  have eq18078 (X0 X1 X2 : G) : sK0 ≠ ((sK0 ◇ ((X2 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))))) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) := superpose eq17613 eq18074 -- forward demodulation 18074,17613
  have eq18082 (X0 X1 X2 : G) : sK0 ≠ (sK0 ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) ◇ (X2 ◇ X0)))) := superpose eq17640 eq18078 -- forward demodulation 18078,17640
  have eq18086 (X0 X1 X2 : G) : sK0 ≠ ((sK0 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) := superpose eq17613 eq18082 -- forward demodulation 18082,17613
  subsumption eq18086 eq15131

theorem Equation42323216_implies_Equation102755257 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation102755257 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation102755340_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation102755340 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (X0 ◇ X6)) ◇ ((((X4 ◇ X5) ◇ (X3 ◇ X5)) ◇ X7) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0)) ◇ X7))) = X6 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X4 ◇ X5) ◇ (X3 ◇ X5)) = (((X1 ◇ X1) ◇ X0) ◇ ((((X3 ◇ X4) ◇ X0) ◇ X6) ◇ ((X2 ◇ X2) ◇ X6))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))) := superpose eq6 eq6 -- superposition 6,6
  have eq57 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = ((X0 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq9 eq9 -- superposition 9,9
  have eq71 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = ((X3 ◇ X3) ◇ ((X2 ◇ X0) ◇ (X4 ◇ X4))) := superpose eq9 eq10 -- superposition 10,9
  have eq140 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ X0) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ X0))) := superpose eq57 eq7 -- superposition 7,57
  have eq264 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ X0) ◇ (X1 ◇ X0)) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq57 eq140 -- superposition 140,57
  have eq577 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X0 ◇ (X8 ◇ ((((X3 ◇ X4) ◇ (X5 ◇ X4)) ◇ X6) ◇ (((X7 ◇ X7) ◇ ((X5 ◇ X3) ◇ X2)) ◇ X6)))) = ((X9 ◇ X9) ◇ ((X8 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0))) ◇ (X10 ◇ X10))) := superpose eq8 eq71 -- superposition 71,8
  have eq582 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X4 ◇ (X2 ◇ X3))) = ((X5 ◇ X5) ◇ ((X4 ◇ (X0 ◇ X3)) ◇ (X6 ◇ X6))) := superpose eq57 eq71 -- superposition 71,57
  have eq585 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3))) ◇ X0) = ((X6 ◇ X6) ◇ ((((X5 ◇ X5) ◇ ((X4 ◇ X2) ◇ X0)) ◇ X1) ◇ (X7 ◇ X7))) := superpose eq6 eq71 -- superposition 71,6
  have eq593 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X3 ◇ (X2 ◇ X4)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) = ((X5 ◇ X5) ◇ (((X0 ◇ X4) ◇ X3) ◇ (X6 ◇ X6))) := superpose eq57 eq71 -- superposition 71,57
  have eq624 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((X3 ◇ X3) ◇ (X0 ◇ X1)) := superpose eq10 eq71 -- superposition 71,10
  have eq675 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ X3))) ◇ ((((X4 ◇ X5) ◇ (X6 ◇ X5)) ◇ X7) ◇ (((X8 ◇ X8) ◇ ((X6 ◇ X4) ◇ X1)) ◇ X7))) = X2 := superpose eq71 eq8 -- superposition 8,71
  have eq715 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X2 ◇ X4) ◇ X5) ◇ (X6 ◇ X5)) = (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ X3))) ◇ (X6 ◇ (X1 ◇ X4))) := superpose eq71 eq57 -- superposition 57,71
  have eq733 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = (X0 ◇ X2) := superpose eq71 eq10 -- superposition 10,71
  have eq795 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ ((X2 ◇ X0) ◇ (X3 ◇ X3))) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ ((X4 ◇ X4) ◇ sK0)))) := superpose eq71 eq264 -- superposition 264,71
  have eq796 (X3 X4 : G) : sK0 ≠ (sK1 ◇ ((X3 ◇ X3) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ ((X4 ◇ X4) ◇ sK0)))) := superpose eq6 eq795 -- forward demodulation 795,6
  have eq812 (X0 X1 X2 X3 X4 X6 : G) : ((X2 ◇ X4) ◇ X6) = (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ X3))) ◇ (X6 ◇ (X1 ◇ X4))) := superpose eq733 eq715 -- forward demodulation 715,733
  have eq842 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ X3))) ◇ (((X4 ◇ X5) ◇ (X6 ◇ X5)) ◇ ((X8 ◇ X8) ◇ ((X6 ◇ X4) ◇ X1)))) = X2 := superpose eq733 eq675 -- forward demodulation 675,733
  have eq876 (X0 X1 X3 : G) : (X1 ◇ X0) = ((X3 ◇ X3) ◇ (X0 ◇ X1)) := superpose eq733 eq624 -- forward demodulation 624,733
  have eq898 (X0 X2 X3 X4 X5 X6 : G) : ((X5 ◇ X5) ◇ (((X0 ◇ X4) ◇ X3) ◇ (X6 ◇ X6))) = ((X3 ◇ (X2 ◇ X4)) ◇ (X0 ◇ X2)) := superpose eq733 eq593 -- forward demodulation 593,733
  have eq905 (X0 X1 X2 X4 X5 X6 X7 : G) : ((X6 ◇ X6) ◇ ((((X5 ◇ X5) ◇ ((X4 ◇ X2) ◇ X0)) ◇ X1) ◇ (X7 ◇ X7))) = ((X1 ◇ (X2 ◇ X4)) ◇ X0) := superpose eq733 eq585 -- forward demodulation 585,733
  have eq908 (X0 X2 X3 X4 X5 X6 : G) : ((X5 ◇ X5) ◇ ((X4 ◇ (X0 ◇ X3)) ◇ (X6 ◇ X6))) = ((X0 ◇ X2) ◇ (X4 ◇ (X2 ◇ X3))) := superpose eq733 eq582 -- forward demodulation 582,733
  have eq912 (X0 X1 X2 X3 X4 X5 X7 X8 X9 X10 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0))) ◇ (X10 ◇ X10))) = (X0 ◇ (X8 ◇ (((X3 ◇ X4) ◇ (X5 ◇ X4)) ◇ ((X7 ◇ X7) ◇ ((X5 ◇ X3) ◇ X2))))) := superpose eq733 eq577 -- forward demodulation 577,733
  have eq941 (X0 X1 X2 X3 X4 X6 X8 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X6) ◇ ((X8 ◇ X8) ◇ ((X6 ◇ X4) ◇ X1)))) = X2 := superpose eq733 eq842 -- forward demodulation 842,733
  have eq972 (X0 X2 X3 X4 X6 : G) : ((X3 ◇ (X2 ◇ X4)) ◇ (X0 ◇ X2)) = ((X6 ◇ X6) ◇ ((X0 ◇ X4) ◇ X3)) := superpose eq876 eq898 -- forward demodulation 898,876
  have eq979 (X0 X1 X2 X4 X5 X7 : G) : ((X1 ◇ (X2 ◇ X4)) ◇ X0) = ((X7 ◇ X7) ◇ (((X5 ◇ X5) ◇ ((X4 ◇ X2) ◇ X0)) ◇ X1)) := superpose eq876 eq905 -- forward demodulation 905,876
  have eq982 (X0 X2 X3 X4 X6 : G) : ((X0 ◇ X2) ◇ (X4 ◇ (X2 ◇ X3))) = ((X6 ◇ X6) ◇ (X4 ◇ (X0 ◇ X3))) := superpose eq876 eq908 -- forward demodulation 908,876
  have eq986 (X0 X1 X2 X3 X4 X5 X8 X9 X10 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0))) ◇ (X10 ◇ X10))) = (X0 ◇ (X8 ◇ (((X3 ◇ X4) ◇ (X5 ◇ X4)) ◇ (X2 ◇ (X5 ◇ X3))))) := superpose eq876 eq912 -- forward demodulation 912,876
  have eq1011 (X0 X1 X2 X3 X4 X6 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X6) ◇ (X1 ◇ (X6 ◇ X4)))) = X2 := superpose eq876 eq941 -- forward demodulation 941,876
  have eq1038 (X0 X2 X3 X4 : G) : (X3 ◇ (X0 ◇ X4)) = ((X3 ◇ (X2 ◇ X4)) ◇ (X0 ◇ X2)) := superpose eq876 eq972 -- forward demodulation 972,876
  have eq1045 (X0 X1 X2 X4 X5 : G) : ((X1 ◇ (X2 ◇ X4)) ◇ X0) = (X1 ◇ ((X5 ◇ X5) ◇ ((X4 ◇ X2) ◇ X0))) := superpose eq876 eq979 -- forward demodulation 979,876
  have eq1048 (X0 X2 X3 X4 : G) : ((X0 ◇ X3) ◇ X4) = ((X0 ◇ X2) ◇ (X4 ◇ (X2 ◇ X3))) := superpose eq876 eq982 -- forward demodulation 982,876
  have eq1052 (X0 X1 X2 X3 X5 X8 X9 X10 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0))) ◇ (X10 ◇ X10))) = (X0 ◇ (X8 ◇ ((X3 ◇ X5) ◇ (X2 ◇ (X5 ◇ X3))))) := superpose eq733 eq986 -- forward demodulation 986,733
  have eq1069 (X2 X4 X6 : G) : ((X2 ◇ (X6 ◇ X4)) ◇ (X4 ◇ X6)) = X2 := superpose eq812 eq1011 -- forward demodulation 1011,812
  have eq1095 (X0 X1 X2 X4 : G) : ((X1 ◇ (X2 ◇ X4)) ◇ X0) = (X1 ◇ (X0 ◇ (X4 ◇ X2))) := superpose eq876 eq1045 -- forward demodulation 1045,876
  have eq1100 (X0 X1 X2 X3 X8 X9 X10 : G) : ((X9 ◇ X9) ◇ ((X8 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0))) ◇ (X10 ◇ X10))) = (X0 ◇ (X8 ◇ ((X3 ◇ X3) ◇ X2))) := superpose eq1048 eq1052 -- forward demodulation 1052,1048
  have eq1113 (X2 X4 : G) : (X2 ◇ (X4 ◇ X4)) = X2 := superpose eq1038 eq1069 -- forward demodulation 1069,1038
  have eq1135 (X0 X1 X2 X3 X8 X10 : G) : (X0 ◇ (X8 ◇ ((X3 ◇ X3) ◇ X2))) = ((X10 ◇ X10) ◇ (X8 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0)))) := superpose eq876 eq1100 -- forward demodulation 1100,876
  have eq1163 (X0 X1 X2 X3 X8 : G) : (X0 ◇ (X8 ◇ ((X3 ◇ X3) ◇ X2))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ X8) := superpose eq876 eq1135 -- forward demodulation 1135,876
  have eq1180 (X0 X1 X2 X3 X8 : G) : (X0 ◇ (X8 ◇ ((X3 ◇ X3) ◇ X2))) = ((X1 ◇ X1) ◇ (X8 ◇ (X0 ◇ X2))) := superpose eq1095 eq1163 -- forward demodulation 1163,1095
  have eq1190 (X0 X2 X3 X8 : G) : (X0 ◇ (X8 ◇ ((X3 ◇ X3) ◇ X2))) = ((X0 ◇ X2) ◇ X8) := superpose eq876 eq1180 -- forward demodulation 1180,876
  have eq1211 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ X1) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ X1))) := superpose eq57 eq796 -- superposition 796,57
  have eq1214 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq733 eq1211 -- forward demodulation 1211,733
  have eq1222 (X0 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq1190 eq1214 -- forward demodulation 1214,1190
  have eq1229 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq876 eq1222 -- forward demodulation 1222,876
  subsumption eq1229 eq1113

theorem Equation42323216_implies_Equation102755340 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation102755340 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation105877516_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation105877516 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 : G) : (X0 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)))) = X1 := superpose eq6 eq6 -- superposition 6,6
  have eq15 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq9 eq6 -- superposition 6,9
  have eq41 (X0 X1 X2 : G) : (X0 ◇ ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2))) = X1 := superpose eq15 eq9 -- superposition 9,15
  have eq103 : sK0 ≠ sK0 := superpose eq41 eq7 -- superposition 7,41
  subsumption eq103 rfl

theorem Equation42323216_implies_Equation105877516 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation105877516 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation105877732_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation105877732 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X3 ◇ X3) ◇ X1) ◇ X2) = (((((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2)) ◇ X0) ◇ X4) ◇ (((X5 ◇ X5) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2)) ◇ X4)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 : G) : (X0 ◇ (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)))) = X1 := superpose eq6 eq6 -- superposition 6,6
  have eq31 (X0 X1 X2 X3 X4 X5 : G) : (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ (((X3 ◇ X3) ◇ X1) ◇ ((X1 ◇ X1) ◇ X0))) = ((((X1 ◇ X1) ◇ X0) ◇ X4) ◇ (((X5 ◇ X5) ◇ X1) ◇ X4)) := superpose eq9 eq6 -- superposition 6,9
  have eq65 (X0 X1 X2 X3 : G) : (((X3 ◇ X3) ◇ X1) ◇ X2) = (((X0 ◇ X0) ◇ X1) ◇ X2) := superpose eq8 eq8 -- superposition 8,8
  have eq172 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq65 eq7 -- superposition 7,65
  have eq360 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq65 eq172 -- superposition 172,65
  have eq1359 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ (sK1 ◇ sK1)) ◇ (((X1 ◇ X1) ◇ sK1) ◇ ((sK1 ◇ sK1) ◇ sK0)))) := superpose eq31 eq360 -- superposition 360,31
  subsumption eq1359 eq9

theorem Equation42323216_implies_Equation105877732 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation105877732 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation105881069 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation105881069 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation105881506 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation105881506 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation105881673_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation105881673 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X2 ◇ X2) ◇ X3) ◇ X4) = ((((X1 ◇ X1) ◇ X0) ◇ X5) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ X4)) ◇ X5)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ X3) ◇ (((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0))) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3)) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 : G) : (X0 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X2)))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0))) ◇ X3)) ◇ X4) ◇ (X0 ◇ X4)) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X2)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1)) ◇ X0) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq17 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0)) := superpose eq6 eq10 -- superposition 10,6
  have eq24 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq9 eq17 -- forward demodulation 17,9
  have eq25 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ X3) ◇ X4) = (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ X4))) ◇ X1) := superpose eq6 eq12 -- superposition 12,6
  have eq27 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ X1) = X2 := superpose eq12 eq12 -- superposition 12,12
  have eq44 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ X1) = X2 := superpose eq24 eq27 -- forward demodulation 27,24
  have eq46 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ X3) ◇ X4) = ((((X1 ◇ X1) ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ X4))) ◇ X1) := superpose eq24 eq25 -- forward demodulation 25,24
  have eq52 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ X1) = X2 := superpose eq24 eq44 -- forward demodulation 44,24
  have eq55 (X2 X3 : G) : (((X2 ◇ X2) ◇ X3) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)) = X2 := superpose eq46 eq52 -- forward demodulation 52,46
  have eq67 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ X0)))) := superpose eq24 eq10 -- superposition 10,24
  have eq68 (X0 X1 X2 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X2)) := superpose eq24 eq6 -- superposition 6,24
  have eq74 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq6 eq67 -- forward demodulation 67,6
  have eq103 (X0 X1 X2 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X2)) := superpose eq12 eq8 -- superposition 8,12
  have eq138 (X0 : G) : (X0 ◇ X0) = (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) := superpose eq68 eq103 -- forward demodulation 103,68
  have eq157 (X0 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) := superpose eq24 eq138 -- forward demodulation 138,24
  have eq161 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) := superpose eq24 eq157 -- forward demodulation 157,24
  have eq196 (X0 X1 : G) : (X1 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0))) = X1 := superpose eq74 eq10 -- superposition 10,74
  have eq213 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq74 eq7 -- superposition 7,74
  have eq230 (X0 X1 : G) : (X1 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0))) = X1 := superpose eq24 eq196 -- forward demodulation 196,24
  have eq238 (X0 X1 : G) : (X1 ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) = X1 := superpose eq24 eq230 -- forward demodulation 230,24
  have eq265 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X3)) = ((X3 ◇ X4) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X4)) := superpose eq74 eq9 -- superposition 9,74
  have eq430 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq74 eq238 -- superposition 238,74
  have eq508 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X1 ◇ X1))) = X1 := superpose eq74 eq55 -- superposition 55,74
  have eq511 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) = X1 := superpose eq74 eq55 -- superposition 55,74
  have eq573 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)) = X1 := superpose eq430 eq508 -- forward demodulation 508,430
  have eq631 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ X1) ◇ X2) = ((((X3 ◇ X3) ◇ X1) ◇ X4) ◇ (((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X4)) := superpose eq430 eq8 -- superposition 8,430
  have eq679 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X1) ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq265 eq631 -- forward demodulation 631,265
  have eq730 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) = ((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0)) := superpose eq161 eq9 -- superposition 9,161
  have eq733 (X0 X1 X2 X3 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ X3)) ◇ X0) ◇ (X0 ◇ X0)) = X3 := superpose eq161 eq11 -- superposition 11,161
  have eq738 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ X3)) ◇ X0) = X3 := superpose eq430 eq733 -- forward demodulation 733,430
  have eq741 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) := superpose eq265 eq730 -- forward demodulation 730,265
  have eq754 (X0 X1 X2 X3 : G) : ((((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X2) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X2)) ◇ X3)) ◇ X0) = X3 := superpose eq679 eq738 -- forward demodulation 738,679
  have eq757 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X2) := superpose eq679 eq741 -- forward demodulation 741,679
  have eq760 (X0 X1 X2 X3 : G) : ((((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X2) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X2)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X3)) ◇ X0) = X3 := superpose eq511 eq754 -- forward demodulation 754,511
  have eq763 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ X2) := superpose eq573 eq757 -- forward demodulation 757,573
  have eq765 (X0 X1 X3 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ (((X0 ◇ X0) ◇ X0) ◇ X3)) ◇ X0) = X3 := superpose eq265 eq760 -- forward demodulation 760,265
  have eq767 (X0 X3 : G) : (((((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ X3)) ◇ X0) = X3 := superpose eq679 eq765 -- forward demodulation 765,679
  have eq769 (X0 X3 : G) : (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ X3)) ◇ X0) = X3 := superpose eq161 eq767 -- forward demodulation 767,161
  have eq770 (X0 X3 : G) : ((X3 ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) = X3 := superpose eq763 eq769 -- forward demodulation 769,763
  have eq815 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ X2) ◇ (X1 ◇ X0)) = ((((X3 ◇ X3) ◇ X2) ◇ X4) ◇ (((X3 ◇ X3) ◇ (X0 ◇ X1)) ◇ X4)) := superpose eq763 eq8 -- superposition 8,763
  have eq844 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (X2 ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X1)))) := superpose eq763 eq10 -- superposition 10,763
  have eq869 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (X2 ◇ ((X3 ◇ X3) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X1)))) := superpose eq763 eq844 -- forward demodulation 844,763
  have eq887 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ X2) ◇ (X1 ◇ X0)) = ((((X3 ◇ X3) ◇ X2) ◇ X4) ◇ ((X1 ◇ X0) ◇ X4)) := superpose eq763 eq815 -- forward demodulation 815,763
  have eq909 (X0 X1 X2 : G) : (X1 ◇ X0) = (X2 ◇ ((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ X2))) := superpose eq763 eq869 -- forward demodulation 869,763
  have eq1066 : sK0 ≠ (sK1 ◇ ((((((sK1 ◇ sK1) ◇ sK1) ◇ ((sK1 ◇ sK1) ◇ sK1)) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq770 eq213 -- superposition 213,770
  have eq1086 : sK0 ≠ (sK1 ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq887 eq1066 -- forward demodulation 1066,887
  have eq1122 : sK0 ≠ (sK0 ◇ (sK0 ◇ sK0)) := superpose eq909 eq1086 -- forward demodulation 1086,909
  subsumption eq1122 eq430

theorem Equation42323216_implies_Equation105881673 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation105881673 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation42323216_implies_Equation102744082
#print axioms HNAllLaws.Equation102747350_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation102747350
#print axioms HNAllLaws.Equation42323216_implies_Equation102751108
#print axioms HNAllLaws.Equation102755257_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation102755257
#print axioms HNAllLaws.Equation102755340_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation102755340
#print axioms HNAllLaws.Equation105877516_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation105877516
#print axioms HNAllLaws.Equation105877732_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation105877732
#print axioms HNAllLaws.Equation42323216_implies_Equation105881069
#print axioms HNAllLaws.Equation42323216_implies_Equation105881506
#print axioms HNAllLaws.Equation105881673_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation105881673
