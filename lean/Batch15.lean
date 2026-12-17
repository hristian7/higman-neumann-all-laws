import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation42323216_implies_Equation125133544 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation125133544 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation125133690 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation125133690 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation125134008_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation125134008 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X4) ◇ X2)) ◇ (X4 ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X5 ◇ X4) = ((((X1 ◇ X1) ◇ X0) ◇ ((X6 ◇ X7) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ X5) ◇ X3)))) ◇ (X7 ◇ X6)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ (X0 ◇ X2)) ◇ ((X7 ◇ X6) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X0)) ◇ ((X6 ◇ X7) ◇ X5)))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X4)) ◇ X0) ◇ (((X3 ◇ X2) ◇ X6) ◇ ((X5 ◇ X5) ◇ (X6 ◇ X0)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ (((X4 ◇ X5) ◇ (((X6 ◇ X6) ◇ (X7 ◇ X0)) ◇ ((X5 ◇ X4) ◇ X7))) ◇ X2)) ◇ X0) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq48 (X0 X1 X2 X3 : G) : (X2 ◇ X3) = ((X0 ◇ X1) ◇ ((X3 ◇ X2) ◇ (X1 ◇ X0))) := superpose eq10 eq8 -- superposition 8,10
  have eq76 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X2) ◇ X0) = (((X1 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ (X3 ◇ X0))) := superpose eq6 eq48 -- superposition 48,6
  have eq77 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0))) = ((((X5 ◇ X5) ◇ (X6 ◇ X1)) ◇ ((X4 ◇ X3) ◇ X6)) ◇ X0) := superpose eq10 eq48 -- superposition 48,10
  have eq82 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X2)) = (X2 ◇ X1) := superpose eq48 eq10 -- superposition 10,48
  have eq109 (X0 X1 X2 X3 X4 X6 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0))) = (((X1 ◇ X6) ◇ ((X4 ◇ X3) ◇ X6)) ◇ X0) := superpose eq82 eq77 -- forward demodulation 77,82
  have eq110 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ X0) = (((X1 ◇ X2) ◇ X3) ◇ (X0 ◇ X3)) := superpose eq82 eq76 -- forward demodulation 76,82
  have eq124 (X0 X1 X3 X4 X6 : G) : (((X1 ◇ X6) ◇ ((X4 ◇ X3) ◇ X6)) ◇ X0) = (X1 ◇ (X0 ◇ (X3 ◇ X4))) := superpose eq82 eq109 -- forward demodulation 109,82
  have eq158 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X2 ◇ X2) ◇ (X3 ◇ X4)) ◇ ((X5 ◇ X5) ◇ X3)) ◇ ((X6 ◇ X7) ◇ ((X0 ◇ X1) ◇ ((X7 ◇ X6) ◇ (X1 ◇ X0))))) = X4 := superpose eq48 eq9 -- superposition 9,48
  have eq216 (X2 X3 X4 X5 X6 X7 : G) : ((((X2 ◇ X2) ◇ (X3 ◇ X4)) ◇ ((X5 ◇ X5) ◇ X3)) ◇ ((X6 ◇ X7) ◇ (X6 ◇ X7))) = X4 := superpose eq48 eq158 -- forward demodulation 158,48
  have eq264 (X3 X4 X5 X6 X7 : G) : (((X4 ◇ X3) ◇ ((X5 ◇ X5) ◇ X3)) ◇ ((X6 ◇ X7) ◇ (X6 ◇ X7))) = X4 := superpose eq82 eq216 -- forward demodulation 216,82
  have eq305 (X4 X5 X6 X7 : G) : (X4 ◇ (((X6 ◇ X7) ◇ (X6 ◇ X7)) ◇ (X5 ◇ X5))) = X4 := superpose eq124 eq264 -- forward demodulation 264,124
  have eq345 (X4 X5 : G) : (X4 ◇ (X5 ◇ X5)) = X4 := superpose eq82 eq305 -- forward demodulation 305,82
  have eq471 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = (X0 ◇ ((X2 ◇ X1) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq345 eq48 -- superposition 48,345
  have eq599 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X2 ◇ X2) = (((X0 ◇ X1) ◇ (((X3 ◇ X4) ◇ (((X5 ◇ X5) ◇ (X6 ◇ X7)) ◇ ((X4 ◇ X3) ◇ X6))) ◇ (X1 ◇ X0))) ◇ X7) := superpose eq48 eq11 -- superposition 11,48
  have eq730 (X2 X3 X4 X5 X6 X7 : G) : (X2 ◇ X2) = (((((X5 ◇ X5) ◇ (X6 ◇ X7)) ◇ ((X4 ◇ X3) ◇ X6)) ◇ (X3 ◇ X4)) ◇ X7) := superpose eq48 eq599 -- forward demodulation 599,48
  have eq794 (X2 X7 : G) : (X2 ◇ X2) = (X7 ◇ X7) := superpose eq6 eq730 -- forward demodulation 730,6
  have eq1106 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq794 eq7 -- superposition 7,794
  have eq1148 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq110 eq1106 -- forward demodulation 1106,110
  have eq1202 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq471 eq1148 -- forward demodulation 1148,471
  subsumption eq1202 eq345

theorem Equation42323216_implies_Equation125134008 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation125134008 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation126410158_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation126410158 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ X0)) ◇ (X3 ◇ X2)) ◇ (X1 ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X4)) ◇ (X5 ◇ (((X1 ◇ X1) ◇ ((X3 ◇ X1) ◇ X0)) ◇ (X2 ◇ X3)))) ◇ ((X1 ◇ X2) ◇ X5)) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X1) = (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X0) ◇ (X4 ◇ ((X3 ◇ X3) ◇ ((X2 ◇ X3) ◇ X0)))) ◇ ((X1 ◇ X2) ◇ X4)) := superpose eq6 eq6 -- superposition 6,6
  have eq16 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ X2) = (((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X4) ◇ X0) ◇ ((X2 ◇ X3) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X5 ◇ (X1 ◇ X1)) ◇ X0)) ◇ (((X3 ◇ X1) ◇ X4) ◇ X5)))) := superpose eq6 eq9 -- superposition 9,6
  have eq18 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X2) ◇ X0)) ◇ (X4 ◇ X3))) = ((((X0 ◇ X0) ◇ X5) ◇ (X6 ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X4) ◇ X1) ◇ X5)))) ◇ (X0 ◇ X6)) := superpose eq6 eq9 -- superposition 9,6
  have eq266 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X3) = (X0 ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ (X3 ◇ (X1 ◇ X4)))) ◇ (X4 ◇ X2))) := superpose eq18 eq9 -- superposition 9,18
  have eq586 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X4 ◇ X4) ◇ ((X5 ◇ X4) ◇ (X1 ◇ (X4 ◇ X6)))) ◇ (X6 ◇ X5)) = (((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (X0 ◇ X1)) ◇ (X7 ◇ (((X2 ◇ X2) ◇ ((X8 ◇ X2) ◇ X0)) ◇ (X3 ◇ X8)))) ◇ ((X2 ◇ X3) ◇ X7)) := superpose eq266 eq8 -- superposition 8,266
  have eq607 (X1 X4 X5 X6 : G) : (((X4 ◇ X4) ◇ ((X5 ◇ X4) ◇ (X1 ◇ (X4 ◇ X6)))) ◇ (X6 ◇ X5)) = X1 := superpose eq8 eq586 -- forward demodulation 586,8
  have eq876 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X1) ◇ X2)) ◇ (X4 ◇ X0)) = ((X3 ◇ X3) ◇ ((X4 ◇ X3) ◇ (X2 ◇ (X3 ◇ X1)))) := superpose eq266 eq607 -- superposition 607,266
  have eq1870 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ ((X2 ◇ (X3 ◇ X1)) ◇ (X0 ◇ X3)))) = X2 := superpose eq876 eq607 -- superposition 607,876
  have eq2008 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ (X4 ◇ X0)) = (((((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ X2)) ◇ (X3 ◇ X1)) ◇ (X5 ◇ X3)) ◇ (X4 ◇ X5)) := superpose eq876 eq6 -- superposition 6,876
  have eq2383 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X1) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ (X1 ◇ X3))) = ((((X1 ◇ X1) ◇ X0) ◇ (X4 ◇ X1)) ◇ (X1 ◇ X4)) := superpose eq1870 eq6 -- superposition 6,1870
  have eq2397 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ (X3 ◇ X2)) ◇ (X1 ◇ X3)) = ((X0 ◇ (X4 ◇ X2)) ◇ (X1 ◇ X4)) := superpose eq1870 eq6 -- superposition 6,1870
  have eq4505 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ ((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ X0)) ◇ (X1 ◇ X3))) = X2 := superpose eq2383 eq6 -- superposition 6,2383
  have eq5088 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X3) ◇ (X0 ◇ (X3 ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ (X3 ◇ X3)))))) = X1 := superpose eq4505 eq4505 -- superposition 4505,4505
  have eq5090 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X2) = ((X4 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ (X0 ◇ X3))) := superpose eq2397 eq4505 -- superposition 4505,2397
  have eq5171 (X0 X1 X2 : G) : (((X1 ◇ (((X0 ◇ X0) ◇ X2) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ X0) ◇ (X0 ◇ (X0 ◇ X2))) = X1 := superpose eq5088 eq4505 -- superposition 4505,5088
  have eq5221 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X2) = ((X4 ◇ X1) ◇ ((X0 ◇ X1) ◇ (((X1 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X1 ◇ X3)))) := superpose eq2383 eq5090 -- superposition 5090,2383
  have eq5334 (X0 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) = X0 := superpose eq5221 eq5088 -- superposition 5088,5221
  have eq5351 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq5334 eq5090 -- superposition 5090,5334
  have eq5365 (X0 X1 : G) : ((X0 ◇ (X1 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X1)) = X0 := superpose eq5334 eq6 -- superposition 6,5334
  have eq5441 (X0 X1 X2 : G) : (X1 ◇ (X2 ◇ (X0 ◇ X0))) = ((X1 ◇ X0) ◇ ((X2 ◇ X0) ◇ (X0 ◇ (X0 ◇ (X0 ◇ X0))))) := superpose eq5365 eq5221 -- superposition 5221,5365
  have eq5478 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ (X2 ◇ ((X0 ◇ X0) ◇ X3))) ◇ (X4 ◇ X2)) = ((X1 ◇ X0) ◇ (X4 ◇ (X0 ◇ (X3 ◇ (X0 ◇ X0))))) := superpose eq5365 eq2397 -- superposition 2397,5365
  have eq5502 (X0 : G) : ((X0 ◇ ((X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) = X0 := superpose eq5351 eq5365 -- superposition 5365,5351
  have eq5517 (X0 : G) : ((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ (X0 ◇ X0)) = X0 := superpose eq5478 eq5502 -- forward demodulation 5502,5478
  have eq5519 (X0 : G) : ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X0 := superpose eq5351 eq5517 -- forward demodulation 5517,5351
  have eq5529 (X0 X1 : G) : ((X0 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X0 := superpose eq5519 eq2397 -- superposition 2397,5519
  have eq5530 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq5519 eq1870 -- superposition 1870,5519
  have eq5536 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq5519 eq5365 -- superposition 5365,5519
  have eq5543 (X0 X1 : G) : (X0 ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ ((X0 ◇ X1) ◇ (X0 ◇ (X1 ◇ X0)))) := superpose eq5519 eq1870 -- superposition 1870,5519
  have eq5574 (X0 X1 X2 X3 : G) : ((X1 ◇ (X2 ◇ (X0 ◇ X0))) ◇ (X3 ◇ X2)) = ((X1 ◇ X0) ◇ (X3 ◇ (X0 ◇ (X0 ◇ X0)))) := superpose eq5519 eq2397 -- superposition 2397,5519
  have eq5586 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq5543 eq5536 -- forward demodulation 5536,5543
  have eq6191 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = ((((X1 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2)) := superpose eq5586 eq6 -- superposition 6,5586
  have eq6196 (X0 X1 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) := superpose eq5586 eq6 -- superposition 6,5586
  have eq6204 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X0)) = ((((X0 ◇ X0) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)) ◇ (X1 ◇ X3)) := superpose eq5586 eq2008 -- superposition 2008,5586
  have eq6205 (X0 X1 X2 : G) : (X1 ◇ (X0 ◇ X0)) = ((X1 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (X0 ◇ X2))) := superpose eq5586 eq5090 -- superposition 5090,5586
  have eq6209 (X0 X1 : G) : (((X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ X0) ◇ (X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) = X1 := superpose eq5586 eq5171 -- superposition 5171,5586
  have eq6293 (X0 X1 : G) : ((X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ X0) = X1 := superpose eq5351 eq6209 -- forward demodulation 6209,5351
  have eq6295 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = ((X1 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ (X0 ◇ (X0 ◇ X0))))) := superpose eq5574 eq6205 -- forward demodulation 6205,5574
  have eq6298 (X0 X1 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq6204 eq6191 -- forward demodulation 6191,6204
  have eq6300 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = (X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq5441 eq6295 -- forward demodulation 6295,5441
  have eq6309 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq5586 eq5529 -- superposition 5529,5586
  have eq6382 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq6298 eq6309 -- forward demodulation 6309,6298
  have eq6468 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X2 ◇ X0)) ◇ (X0 ◇ X2))) := superpose eq6382 eq5090 -- superposition 5090,6382
  have eq6471 (X0 X1 : G) : (((X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ X0) ◇ (X0 ◇ (X0 ◇ (X0 ◇ X0)))) = X1 := superpose eq6382 eq5171 -- superposition 5171,6382
  have eq6504 (X0 X1 : G) : (((X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ X0) ◇ (X0 ◇ X0)) = X1 := superpose eq5586 eq6471 -- forward demodulation 6471,5586
  have eq6505 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq6196 eq6468 -- forward demodulation 6468,6196
  have eq6511 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq6293 eq6504 -- forward demodulation 6504,6293
  have eq6560 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((((X1 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X3 ◇ X0)) ◇ (X1 ◇ X3)) := superpose eq6511 eq6 -- superposition 6,6511
  have eq6565 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X0) ◇ (X2 ◇ X0)) = ((((X0 ◇ X0) ◇ (X3 ◇ X1)) ◇ (X4 ◇ X3)) ◇ (X2 ◇ X4)) := superpose eq6511 eq2008 -- superposition 2008,6511
  have eq6644 (X0 X1 : G) : (X1 ◇ X1) = (((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) := superpose eq6511 eq5529 -- superposition 5529,6511
  have eq6670 (X1 X2 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq6565 eq6560 -- forward demodulation 6560,6565
  have eq6694 (X1 X2 : G) : (X1 ◇ X1) = (X2 ◇ X2) := superpose eq6505 eq6670 -- forward demodulation 6670,6505
  have eq6799 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = ((X1 ◇ X3) ◇ ((X2 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X3 ◇ X3)))) := superpose eq6694 eq5221 -- superposition 5221,6694
  have eq6807 (X0 X1 X2 : G) : (((X1 ◇ ((X0 ◇ X0) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ X2) ◇ (X2 ◇ (X2 ◇ (X2 ◇ X2)))) = X1 := superpose eq6694 eq5171 -- superposition 5171,6694
  have eq6809 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq6694 eq7 -- superposition 7,6694
  have eq6854 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = ((X1 ◇ X3) ◇ ((((X0 ◇ X0) ◇ (X4 ◇ X2)) ◇ (X3 ◇ X4)) ◇ (X0 ◇ X0))) := superpose eq6694 eq5090 -- superposition 5090,6694
  have eq6892 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = ((X1 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X4 ◇ X2)) ◇ (X3 ◇ X4))) := superpose eq6511 eq6854 -- forward demodulation 6854,6511
  have eq6924 (X0 X1 X2 : G) : (((X1 ◇ ((X0 ◇ X0) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ X2) ◇ (X2 ◇ X2)) = X1 := superpose eq6511 eq6807 -- forward demodulation 6807,6511
  have eq6929 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = ((X1 ◇ X3) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X0))) := superpose eq6511 eq6799 -- forward demodulation 6799,6511
  have eq7001 (X0 X1 X2 : G) : ((X1 ◇ ((X0 ◇ X0) ◇ (X2 ◇ (X1 ◇ X1)))) ◇ X2) = X1 := superpose eq6505 eq6924 -- forward demodulation 6924,6505
  have eq7004 (X1 X2 X3 : G) : (X1 ◇ X2) = ((X1 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq6511 eq6929 -- forward demodulation 6929,6511
  have eq7023 (X0 X1 X2 : G) : ((X1 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X2) = X1 := superpose eq6511 eq7001 -- forward demodulation 7001,6511
  have eq7035 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ ((((((sK1 ◇ X0) ◇ (sK1 ◇ X0)) ◇ X1) ◇ X2) ◇ ((sK1 ◇ X0) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ ((X4 ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ X2)) ◇ (((X0 ◇ (X3 ◇ X3)) ◇ X1) ◇ X4)))) ◇ sK2))) := superpose eq16 eq6809 -- superposition 6809,16
  have eq7040 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ (((((sK1 ◇ X0) ◇ (sK1 ◇ X0)) ◇ X1) ◇ X2) ◇ ((sK1 ◇ X0) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ ((X4 ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ X2)) ◇ (((X0 ◇ (X3 ◇ X3)) ◇ X1) ◇ X4)))))) := superpose eq7004 eq7035 -- forward demodulation 7035,7004
  have eq7048 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ (((((sK1 ◇ X0) ◇ (sK1 ◇ X0)) ◇ X1) ◇ X2) ◇ ((sK1 ◇ X0) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ ((X4 ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ X2)) ◇ ((X0 ◇ X1) ◇ X4)))))) := superpose eq6511 eq7040 -- forward demodulation 7040,6511
  have eq7056 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ (((((sK1 ◇ X0) ◇ (sK1 ◇ X0)) ◇ X1) ◇ X2) ◇ ((sK1 ◇ X0) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ ((X4 ◇ (X3 ◇ X3)) ◇ X2)) ◇ ((X0 ◇ X1) ◇ X4)))))) := superpose eq6300 eq7048 -- forward demodulation 7048,6300
  have eq7064 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ (((((sK1 ◇ X0) ◇ (sK1 ◇ X0)) ◇ X1) ◇ X2) ◇ ((sK1 ◇ X0) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ (X4 ◇ X2)) ◇ ((X0 ◇ X1) ◇ X4)))))) := superpose eq6511 eq7056 -- forward demodulation 7056,6511
  have eq7071 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ (((((sK1 ◇ X0) ◇ (sK1 ◇ X0)) ◇ X1) ◇ X2) ◇ ((sK1 ◇ X0) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X2)) ◇ ((X0 ◇ X1) ◇ X4)))))) := superpose eq6644 eq7064 -- forward demodulation 7064,6644
  have eq7077 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ ((((sK1 ◇ sK1) ◇ X1) ◇ X2) ◇ ((sK1 ◇ X0) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X2)) ◇ ((X0 ◇ X1) ◇ X4)))))) := superpose eq7004 eq7071 -- forward demodulation 7071,7004
  have eq7119 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((sK1 ◇ X3) ◇ (((X1 ◇ X1) ◇ (X4 ◇ X2)) ◇ ((X3 ◇ (sK1 ◇ sK1)) ◇ X4)))))) := superpose eq6694 eq7077 -- superposition 7077,6694
  have eq7830 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((sK1 ◇ X3) ◇ (((X1 ◇ X1) ◇ (X4 ◇ X2)) ◇ (X3 ◇ X4)))))) := superpose eq6511 eq7119 -- forward demodulation 7119,6511
  have eq8081 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ (((X0 ◇ X0) ◇ X2) ◇ (sK1 ◇ X2)))) := superpose eq6892 eq7830 -- forward demodulation 7830,6892
  have eq8247 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq7004 eq8081 -- forward demodulation 8081,7004
  have eq8523 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (((((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ ((X1 ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK1)) ◇ (X2 ◇ X1)) ◇ (X3 ◇ X2)) ◇ (((X4 ◇ X4) ◇ sK0) ◇ X3)) := superpose eq2008 eq8247 -- superposition 8247,2008
  have eq8524 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (((((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ X1) ◇ (X2 ◇ X1)) ◇ (X3 ◇ X2)) ◇ (((X4 ◇ X4) ◇ sK0) ◇ X3)) := superpose eq7023 eq8523 -- forward demodulation 8523,7023
  have eq8529 (X0 X2 X3 X4 : G) : sK0 ≠ ((((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ X2) ◇ (X3 ◇ X2)) ◇ (((X4 ◇ X4) ◇ sK0) ◇ X3)) := superpose eq7004 eq8524 -- forward demodulation 8524,7004
  have eq8534 (X0 X3 X4 : G) : sK0 ≠ (((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ X3) ◇ (((X4 ◇ X4) ◇ sK0) ◇ X3)) := superpose eq7004 eq8529 -- forward demodulation 8529,7004
  have eq8535 (X0 X4 : G) : sK0 ≠ ((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ ((X4 ◇ X4) ◇ sK0)) := superpose eq7004 eq8534 -- forward demodulation 8534,7004
  have eq8536 (X0 X4 : G) : sK0 ≠ ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ sK0)) := superpose eq6644 eq8535 -- forward demodulation 8535,6644
  have eq8552 : sK0 ≠ sK0 := superpose eq5530 eq8536 -- superposition 8536,5530
  subsumption eq8552 rfl

theorem Equation42323216_implies_Equation126410158 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation126410158 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation126413906 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation126413906 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation126414357_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation126414357 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) ◇ (X4 ◇ X2)) ◇ (X3 ◇ X4)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X6)) ◇ (X7 ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0)) ◇ (X5 ◇ X3)))) ◇ ((X4 ◇ X5) ◇ X7)) = X6 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : (X4 ◇ X5) = ((((X1 ◇ X1) ◇ X0) ◇ (X6 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0)))) ◇ ((X5 ◇ X3) ◇ X6)) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X4) ◇ X5)) ◇ X0) ◇ (X4 ◇ (((X6 ◇ X6) ◇ ((X7 ◇ X2) ◇ X0)) ◇ (X3 ◇ X7)))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X5) ◇ X0)) ◇ (X6 ◇ X4))) ◇ X7)) ◇ ((X5 ◇ X6) ◇ X2)) ◇ X0) = X7 := superpose eq6 eq6 -- superposition 6,6
  have eq16 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X1 ◇ X2) = ((((X3 ◇ X3) ◇ X4) ◇ X0) ◇ ((X2 ◇ X8) ◇ (((X5 ◇ X5) ◇ ((X6 ◇ (X7 ◇ X7)) ◇ X0)) ◇ (((X8 ◇ X1) ◇ X4) ◇ X6)))) := superpose eq6 eq9 -- superposition 9,6
  have eq20 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ X0))) = ((((X5 ◇ X5) ◇ X6) ◇ ((X4 ◇ X7) ◇ ((X8 ◇ X8) ◇ (((X7 ◇ X3) ◇ X1) ◇ X6)))) ◇ X0) := superpose eq6 eq9 -- superposition 9,6
  have eq155 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3))) ◇ (X5 ◇ X2))) ◇ (X5 ◇ X4)) = X0 := superpose eq11 eq6 -- superposition 6,11
  have eq222 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X2) = ((X0 ◇ X0) ◇ (((X2 ◇ X3) ◇ ((X1 ◇ X1) ◇ X3)) ◇ X4)) := superpose eq155 eq6 -- superposition 6,155
  have eq376 (X0 X1 X2 X3 : G) : (X2 ◇ X0) = ((X3 ◇ X3) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ X2)) := superpose eq222 eq222 -- superposition 222,222
  have eq378 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ X0) = ((X3 ◇ X3) ◇ (X0 ◇ (X1 ◇ X2))) := superpose eq155 eq222 -- superposition 222,155
  have eq774 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X6 ◇ X6) ◇ (X0 ◇ X1)) = (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ (X5 ◇ X3)))) := superpose eq155 eq376 -- superposition 376,155
  have eq797 (X0 X1 X2 X3 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ (X3 ◇ X3)))) := superpose eq376 eq6 -- superposition 6,376
  have eq801 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ X3) ◇ (((X2 ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ X7)))) ◇ (X4 ◇ X1)) ◇ X5) = X7 := superpose eq376 eq10 -- superposition 10,376
  have eq829 (X0 X1 X2 : G) : (X0 ◇ X1) = (X0 ◇ (X1 ◇ (X2 ◇ X2))) := superpose eq376 eq222 -- superposition 222,376
  have eq843 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X3 ◇ X3) ◇ (((X4 ◇ X0) ◇ (X5 ◇ X5)) ◇ X6)) ◇ (X1 ◇ X4)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X2))) = X6 := superpose eq376 eq10 -- superposition 10,376
  have eq907 (X0 X1 X2 X4 X6 : G) : (((X6 ◇ (X4 ◇ X0)) ◇ (X1 ◇ X4)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X2))) = X6 := superpose eq376 eq843 -- forward demodulation 843,376
  have eq924 (X1 X2 X3 X4 X5 X6 X7 : G) : (((((X3 ◇ X3) ◇ (((X2 ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ X7)) ◇ (X1 ◇ X2)) ◇ (X4 ◇ X1)) ◇ X5) = X7 := superpose eq378 eq801 -- forward demodulation 801,378
  have eq928 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq829 eq797 -- forward demodulation 797,829
  have eq940 (X0 X1 X3 X4 X5 X6 : G) : ((X6 ◇ X6) ◇ (X0 ◇ X1)) = (X1 ◇ (X0 ◇ (((X5 ◇ X4) ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)))) := superpose eq378 eq774 -- forward demodulation 774,378
  have eq948 (X0 X1 X4 X6 : G) : (((X6 ◇ (X4 ◇ X0)) ◇ (X1 ◇ X4)) ◇ (X0 ◇ X1)) = X6 := superpose eq829 eq907 -- forward demodulation 907,829
  have eq954 (X1 X2 X3 X4 X5 X7 : G) : (((((X3 ◇ X3) ◇ (((X2 ◇ X4) ◇ X5) ◇ X7)) ◇ (X1 ◇ X2)) ◇ (X4 ◇ X1)) ◇ X5) = X7 := superpose eq829 eq924 -- forward demodulation 924,829
  have eq961 (X0 X1 X3 X5 X6 : G) : ((X6 ◇ X6) ◇ (X0 ◇ X1)) = (X1 ◇ (X0 ◇ ((X5 ◇ X3) ◇ (X5 ◇ X3)))) := superpose eq928 eq940 -- forward demodulation 940,928
  have eq966 (X0 X1 X6 : G) : (X1 ◇ X0) = ((X6 ◇ X6) ◇ (X0 ◇ X1)) := superpose eq829 eq961 -- forward demodulation 961,829
  have eq1031 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ ((X5 ◇ (((X6 ◇ X6) ◇ ((X7 ◇ X8) ◇ X9)) ◇ (X10 ◇ X7))) ◇ X0)) ◇ ((X8 ◇ X10) ◇ X5))) ◇ X11))) = ((((X12 ◇ X12) ◇ X13) ◇ (X0 ◇ ((X14 ◇ X14) ◇ (((X9 ◇ X3) ◇ X1) ◇ X13)))) ◇ X11) := superpose eq11 eq20 -- superposition 20,11
  have eq1043 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((((X3 ◇ X4) ◇ X5) ◇ X6) ◇ X7))) = ((((X8 ◇ X8) ◇ X9) ◇ ((X6 ◇ (((X10 ◇ X10) ◇ (X11 ◇ X0)) ◇ (X5 ◇ (((X12 ◇ X12) ◇ ((X13 ◇ X3) ◇ X11)) ◇ (X4 ◇ X13))))) ◇ ((X14 ◇ X14) ◇ ((X0 ◇ X1) ◇ X9)))) ◇ X7) := superpose eq8 eq20 -- superposition 20,8
  have eq1046 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 : G) : (X2 ◇ ((X3 ◇ X3) ◇ ((((X1 ◇ X4) ◇ (((X5 ◇ X5) ◇ ((X6 ◇ (X7 ◇ X7)) ◇ X8)) ◇ (((X4 ◇ X0) ◇ X9) ◇ X6))) ◇ X10) ◇ X11))) = ((((X12 ◇ X12) ◇ X13) ◇ ((X10 ◇ (((X14 ◇ X14) ◇ X9) ◇ X8)) ◇ ((X15 ◇ X15) ◇ (((X0 ◇ X1) ◇ X2) ◇ X13)))) ◇ X11) := superpose eq16 eq20 -- superposition 20,16
  have eq1068 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((X2 ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X0) ◇ X5))) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X7) ◇ X8))) = ((((X9 ◇ X9) ◇ ((X1 ◇ X4) ◇ X2)) ◇ ((X7 ◇ (X10 ◇ X10)) ◇ ((X11 ◇ X11) ◇ (X0 ◇ X1)))) ◇ X8) := superpose eq9 eq20 -- superposition 20,9
  have eq1072 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 : G) : (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ (((X5 ◇ X2) ◇ X0) ◇ X7))) ◇ ((X8 ◇ X8) ◇ ((X7 ◇ X9) ◇ X10))) = ((((X11 ◇ X11) ◇ X4) ◇ ((X9 ◇ (X12 ◇ X12)) ◇ ((X13 ◇ X13) ◇ (X0 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X4)))))) ◇ X10) := superpose eq20 eq20 -- superposition 20,20
  have eq1073 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ (X6 ◇ X3)) ◇ ((X7 ◇ X7) ◇ ((X1 ◇ X8) ◇ X9))) = ((((X10 ◇ X10) ◇ (X6 ◇ X5)) ◇ ((X8 ◇ X0) ◇ ((X11 ◇ X11) ◇ (X0 ◇ X1)))) ◇ X9) := superpose eq155 eq20 -- superposition 20,155
  have eq1091 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X2 ◇ ((X5 ◇ X5) ◇ ((X1 ◇ X0) ◇ X6))) = ((((X7 ◇ X7) ◇ X3) ◇ ((((X0 ◇ X1) ◇ X2) ◇ X3) ◇ (X4 ◇ X4))) ◇ X6) := superpose eq376 eq20 -- superposition 20,376
  have eq1092 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : (X2 ◇ ((X9 ◇ X9) ◇ ((X6 ◇ X7) ◇ X10))) = ((((X11 ◇ X11) ◇ X8) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)) ◇ X1)))) ◇ X8)) ◇ X10) := superpose eq20 eq20 -- superposition 20,20
  have eq1113 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((X10 ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((((X5 ◇ X2) ◇ X7) ◇ X8) ◇ (X9 ◇ X8)))) ◇ X1)))) ◇ X7)) ◇ ((X11 ◇ X11) ◇ X9)) = X10 := superpose eq20 eq155 -- superposition 155,20
  have eq1126 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X8 ◇ X6) = ((X9 ◇ X9) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ (X6 ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)))) ◇ X7) ◇ X8)) := superpose eq20 eq222 -- superposition 222,20
  have eq1221 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ (((X6 ◇ X2) ◇ X0) ◇ (X5 ◇ X5))) = ((X0 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3)))) ◇ (X6 ◇ X4)) := superpose eq20 eq6 -- superposition 6,20
  have eq1372 (X0 X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ (((X6 ◇ X2) ◇ X0) ◇ (X5 ◇ X5))) = ((X0 ◇ ((X4 ◇ X3) ◇ (X2 ◇ X3))) ◇ (X6 ◇ X4)) := superpose eq378 eq1221 -- forward demodulation 1221,378
  have eq1467 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X8 ◇ X6) = (X8 ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ (X6 ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)))) ◇ X7)) := superpose eq966 eq1126 -- forward demodulation 1126,966
  have eq1479 (X0 X1 X2 X3 X5 X6 X7 X8 X9 X10 X11 : G) : ((X10 ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ (X1 ◇ ((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((((X5 ◇ X2) ◇ X7) ◇ X8) ◇ (X9 ◇ X8))))))) ◇ X7)) ◇ ((X11 ◇ X11) ◇ X9)) = X10 := superpose eq966 eq1113 -- forward demodulation 1113,966
  have eq1500 (X0 X1 X2 X3 X4 X5 X6 X7 X9 X10 X11 : G) : (X2 ◇ ((X9 ◇ X9) ◇ ((X6 ◇ X7) ◇ X10))) = (((X11 ◇ X11) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)) ◇ X1))))) ◇ X10) := superpose eq928 eq1092 -- forward demodulation 1092,928
  have eq1501 (X0 X1 X2 X3 X5 X6 X7 : G) : (X2 ◇ ((X5 ◇ X5) ◇ ((X1 ◇ X0) ◇ X6))) = ((((X7 ◇ X7) ◇ X3) ◇ (((X0 ◇ X1) ◇ X2) ◇ X3)) ◇ X6) := superpose eq829 eq1091 -- forward demodulation 1091,829
  have eq1519 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ (X6 ◇ X3)) ◇ ((X7 ◇ X7) ◇ ((X1 ◇ X8) ◇ X9))) = ((((X10 ◇ X10) ◇ (X6 ◇ X5)) ◇ ((X8 ◇ X0) ◇ (X1 ◇ X0))) ◇ X9) := superpose eq966 eq1073 -- forward demodulation 1073,966
  have eq1520 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 : G) : (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ (((X5 ◇ X2) ◇ X0) ◇ X7))) ◇ ((X8 ◇ X8) ◇ ((X7 ◇ X9) ◇ X10))) = ((((X11 ◇ X11) ◇ X4) ◇ ((X9 ◇ (X12 ◇ X12)) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X4)) ◇ X0))) ◇ X10) := superpose eq378 eq1072 -- forward demodulation 1072,378
  have eq1524 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((X2 ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X0) ◇ X5))) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X7) ◇ X8))) = ((((X9 ◇ X9) ◇ ((X1 ◇ X4) ◇ X2)) ◇ ((X7 ◇ (X10 ◇ X10)) ◇ (X1 ◇ X0))) ◇ X8) := superpose eq966 eq1068 -- forward demodulation 1068,966
  have eq1544 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 : G) : (X2 ◇ ((X3 ◇ X3) ◇ ((((X1 ◇ X4) ◇ (((X5 ◇ X5) ◇ ((X6 ◇ (X7 ◇ X7)) ◇ X8)) ◇ (((X4 ◇ X0) ◇ X9) ◇ X6))) ◇ X10) ◇ X11))) = ((((X12 ◇ X12) ◇ X13) ◇ ((X10 ◇ (((X14 ◇ X14) ◇ X9) ◇ X8)) ◇ (X13 ◇ ((X0 ◇ X1) ◇ X2)))) ◇ X11) := superpose eq966 eq1046 -- forward demodulation 1046,966
  have eq1547 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((((X3 ◇ X4) ◇ X5) ◇ X6) ◇ X7))) = ((((X8 ◇ X8) ◇ X9) ◇ ((X6 ◇ (((X10 ◇ X10) ◇ (X11 ◇ X0)) ◇ (X5 ◇ (((X12 ◇ X12) ◇ ((X13 ◇ X3) ◇ X11)) ◇ (X4 ◇ X13))))) ◇ (X9 ◇ (X0 ◇ X1)))) ◇ X7) := superpose eq966 eq1043 -- forward demodulation 1043,966
  have eq1558 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (((X4 ◇ X4) ◇ ((X5 ◇ (((X6 ◇ X6) ◇ ((X7 ◇ X8) ◇ X9)) ◇ (X10 ◇ X7))) ◇ X0)) ◇ ((X8 ◇ X10) ◇ X5))) ◇ X11))) = ((((X12 ◇ X12) ◇ X13) ◇ (X0 ◇ (X13 ◇ ((X9 ◇ X3) ◇ X1)))) ◇ X11) := superpose eq966 eq1031 -- forward demodulation 1031,966
  have eq1690 (X0 X2 X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ (((X6 ◇ X2) ◇ X0) ◇ (X5 ◇ X5))) = ((X0 ◇ (X4 ◇ X2)) ◇ (X6 ◇ X4)) := superpose eq928 eq1372 -- forward demodulation 1372,928
  have eq1780 (X0 X1 X2 X3 X5 X6 X7 X8 : G) : (X8 ◇ X6) = (X8 ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ (X1 ◇ ((X3 ◇ X5) ◇ (X6 ◇ ((X5 ◇ X2) ◇ X7)))))) ◇ X7)) := superpose eq966 eq1467 -- forward demodulation 1467,966
  have eq1792 (X0 X1 X2 X3 X5 X7 X8 X9 X10 X11 : G) : ((X10 ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ (X1 ◇ ((X3 ◇ X5) ◇ ((X9 ◇ X8) ◇ (((X5 ◇ X2) ◇ X7) ◇ X8)))))) ◇ X7)) ◇ ((X11 ◇ X11) ◇ X9)) = X10 := superpose eq378 eq1479 -- forward demodulation 1479,378
  have eq1810 (X0 X1 X2 X3 X4 X5 X6 X7 X9 X10 : G) : (X2 ◇ ((X9 ◇ X9) ◇ ((X6 ◇ X7) ◇ X10))) = ((((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)) ◇ X1))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X10) := superpose eq378 eq1500 -- forward demodulation 1500,378
  have eq1811 (X0 X1 X2 X5 X6 X7 : G) : (X2 ◇ ((X5 ◇ X5) ◇ ((X1 ◇ X0) ◇ X6))) = (((X7 ◇ X7) ◇ ((X0 ◇ X1) ◇ X2)) ◇ X6) := superpose eq928 eq1501 -- forward demodulation 1501,928
  have eq1828 (X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ (X6 ◇ X3)) ◇ ((X7 ◇ X7) ◇ ((X1 ◇ X8) ◇ X9))) = ((((X10 ◇ X10) ◇ (X6 ◇ X5)) ◇ (X8 ◇ X1)) ◇ X9) := superpose eq928 eq1519 -- forward demodulation 1519,928
  have eq1829 (X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 : G) : (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ (((X5 ◇ X2) ◇ X0) ◇ X7))) ◇ ((X8 ◇ X8) ◇ ((X7 ◇ X9) ◇ X10))) = ((((X11 ◇ X11) ◇ X4) ◇ ((X9 ◇ (X12 ◇ X12)) ◇ ((X4 ◇ (X2 ◇ X3)) ◇ X0))) ◇ X10) := superpose eq966 eq1520 -- forward demodulation 1520,966
  have eq1833 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X10 : G) : ((X2 ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X0) ◇ X5))) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X7) ◇ X8))) = (((X2 ◇ (X1 ◇ X4)) ◇ ((X7 ◇ (X10 ◇ X10)) ◇ (X1 ◇ X0))) ◇ X8) := superpose eq966 eq1524 -- forward demodulation 1524,966
  have eq1853 (X0 X1 X2 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 : G) : ((((X12 ◇ X12) ◇ X13) ◇ ((X10 ◇ (((X14 ◇ X14) ◇ X9) ◇ X8)) ◇ (X13 ◇ ((X0 ◇ X1) ◇ X2)))) ◇ X11) = (X2 ◇ (X11 ◇ (((X1 ◇ X4) ◇ (((X5 ◇ X5) ◇ ((X6 ◇ (X7 ◇ X7)) ◇ X8)) ◇ (((X4 ◇ X0) ◇ X9) ◇ X6))) ◇ X10))) := superpose eq966 eq1544 -- forward demodulation 1544,966
  have eq1856 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X13 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((((X3 ◇ X4) ◇ X5) ◇ X6) ◇ X7))) = ((((X8 ◇ X8) ◇ X9) ◇ ((X6 ◇ (((X10 ◇ X10) ◇ (X11 ◇ X0)) ◇ (X5 ◇ ((X11 ◇ (X13 ◇ X3)) ◇ (X4 ◇ X13))))) ◇ (X9 ◇ (X0 ◇ X1)))) ◇ X7) := superpose eq966 eq1547 -- forward demodulation 1547,966
  have eq1866 (X0 X1 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 : G) : ((((X12 ◇ X12) ◇ X13) ◇ (X0 ◇ (X13 ◇ ((X9 ◇ X3) ◇ X1)))) ◇ X11) = (X1 ◇ (X11 ◇ (X3 ◇ (((X4 ◇ X4) ◇ ((X5 ◇ (((X6 ◇ X6) ◇ ((X7 ◇ X8) ◇ X9)) ◇ (X10 ◇ X7))) ◇ X0)) ◇ ((X8 ◇ X10) ◇ X5))))) := superpose eq966 eq1558 -- forward demodulation 1558,966
  have eq1988 (X0 X2 X4 X5 X6 : G) : ((X0 ◇ (X4 ◇ X2)) ◇ (X6 ◇ X4)) = ((X5 ◇ X5) ◇ ((X6 ◇ X2) ◇ X0)) := superpose eq378 eq1690 -- forward demodulation 1690,378
  have eq2072 (X0 X1 X2 X3 X5 X7 X9 X10 X11 : G) : ((X10 ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ (X1 ◇ ((X3 ◇ X5) ◇ (X9 ◇ ((X5 ◇ X2) ◇ X7)))))) ◇ X7)) ◇ ((X11 ◇ X11) ◇ X9)) = X10 := superpose eq928 eq1792 -- forward demodulation 1792,928
  have eq2087 (X0 X1 X2 X3 X5 X6 X7 X9 X10 : G) : (X2 ◇ ((X9 ◇ X9) ◇ ((X6 ◇ X7) ◇ X10))) = ((((X2 ◇ X3) ◇ (X1 ◇ ((X3 ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X10) := superpose eq966 eq1810 -- forward demodulation 1810,966
  have eq2088 (X0 X1 X2 X5 X6 : G) : (X2 ◇ ((X5 ◇ X5) ◇ ((X1 ◇ X0) ◇ X6))) = ((X2 ◇ (X0 ◇ X1)) ◇ X6) := superpose eq966 eq1811 -- forward demodulation 1811,966
  have eq2104 (X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ (X6 ◇ X3)) ◇ ((X7 ◇ X7) ◇ ((X1 ◇ X8) ◇ X9))) = (((X5 ◇ X6) ◇ (X8 ◇ X1)) ◇ X9) := superpose eq966 eq1828 -- forward demodulation 1828,966
  have eq2105 (X0 X2 X3 X4 X5 X6 X7 X9 X10 X11 X12 : G) : ((((X11 ◇ X11) ◇ X4) ◇ ((X9 ◇ (X12 ◇ X12)) ◇ ((X4 ◇ (X2 ◇ X3)) ◇ X0))) ◇ X10) = (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ (((X5 ◇ X2) ◇ X0) ◇ X7))) ◇ (X10 ◇ (X7 ◇ X9))) := superpose eq966 eq1829 -- forward demodulation 1829,966
  have eq2108 (X0 X1 X2 X3 X4 X5 X7 X8 X10 : G) : (((X2 ◇ (X1 ◇ X4)) ◇ ((X7 ◇ (X10 ◇ X10)) ◇ (X1 ◇ X0))) ◇ X8) = ((X2 ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X0) ◇ X5))) ◇ (X8 ◇ (X5 ◇ X7))) := superpose eq966 eq1833 -- forward demodulation 1833,966
  have eq2126 (X0 X1 X2 X4 X6 X8 X9 X10 X11 X12 X13 X14 : G) : ((((X12 ◇ X12) ◇ X13) ◇ ((X10 ◇ (((X14 ◇ X14) ◇ X9) ◇ X8)) ◇ (X13 ◇ ((X0 ◇ X1) ◇ X2)))) ◇ X11) = (X2 ◇ (X11 ◇ (((X1 ◇ X4) ◇ ((X8 ◇ X6) ◇ (((X4 ◇ X0) ◇ X9) ◇ X6))) ◇ X10))) := superpose eq376 eq1853 -- forward demodulation 1853,376
  have eq2129 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X11 X13 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((((X3 ◇ X4) ◇ X5) ◇ X6) ◇ X7))) = ((((X8 ◇ X8) ◇ X9) ◇ ((X6 ◇ ((X0 ◇ X11) ◇ (X5 ◇ ((X11 ◇ (X13 ◇ X3)) ◇ (X4 ◇ X13))))) ◇ (X9 ◇ (X0 ◇ X1)))) ◇ X7) := superpose eq966 eq1856 -- forward demodulation 1856,966
  have eq2137 (X0 X1 X3 X5 X6 X7 X8 X9 X10 X11 X12 X13 : G) : ((((X12 ◇ X12) ◇ X13) ◇ (X0 ◇ (X13 ◇ ((X9 ◇ X3) ◇ X1)))) ◇ X11) = (X1 ◇ (X11 ◇ (X3 ◇ ((X0 ◇ (X5 ◇ (((X6 ◇ X6) ◇ ((X7 ◇ X8) ◇ X9)) ◇ (X10 ◇ X7)))) ◇ ((X8 ◇ X10) ◇ X5))))) := superpose eq966 eq1866 -- forward demodulation 1866,966
  have eq2224 (X0 X2 X4 X6 : G) : ((X0 ◇ (X4 ◇ X2)) ◇ (X6 ◇ X4)) = (X0 ◇ (X6 ◇ X2)) := superpose eq966 eq1988 -- forward demodulation 1988,966
  have eq2270 (X9 X10 X11 : G) : ((X10 ◇ X9) ◇ ((X11 ◇ X11) ◇ X9)) = X10 := superpose eq1780 eq2072 -- forward demodulation 2072,1780
  have eq2276 (X0 X1 X2 X3 X5 X6 X7 X10 : G) : ((((X2 ◇ X3) ◇ (X1 ◇ ((X3 ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X10) = (X2 ◇ (X10 ◇ (X6 ◇ X7))) := superpose eq966 eq2087 -- forward demodulation 2087,966
  have eq2277 (X0 X1 X2 X6 : G) : ((X2 ◇ (X0 ◇ X1)) ◇ X6) = (X2 ◇ (X6 ◇ (X1 ◇ X0))) := superpose eq966 eq2088 -- forward demodulation 2088,966
  have eq2287 (X1 X2 X3 X4 X5 X6 X8 X9 : G) : (((X5 ◇ X6) ◇ (X8 ◇ X1)) ◇ X9) = ((((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ (X6 ◇ X3)) ◇ (X9 ◇ (X1 ◇ X8))) := superpose eq966 eq2104 -- forward demodulation 2104,966
  have eq2288 (X0 X2 X3 X4 X5 X7 X9 X10 X11 X12 : G) : ((((X11 ◇ X11) ◇ X4) ◇ ((X9 ◇ (X12 ◇ X12)) ◇ ((X4 ◇ (X2 ◇ X3)) ◇ X0))) ◇ X10) = (((X3 ◇ X5) ◇ (X7 ◇ ((X5 ◇ X2) ◇ X0))) ◇ (X10 ◇ (X7 ◇ X9))) := superpose eq966 eq2105 -- forward demodulation 2105,966
  have eq2290 (X0 X1 X2 X4 X5 X7 X8 X10 : G) : (((X2 ◇ (X1 ◇ X4)) ◇ ((X7 ◇ (X10 ◇ X10)) ◇ (X1 ◇ X0))) ◇ X8) = ((X2 ◇ (X5 ◇ (X4 ◇ X0))) ◇ (X8 ◇ (X5 ◇ X7))) := superpose eq966 eq2108 -- forward demodulation 2108,966
  have eq2303 (X0 X1 X2 X4 X8 X9 X10 X11 X12 X13 X14 : G) : ((((X12 ◇ X12) ◇ X13) ◇ ((X10 ◇ (((X14 ◇ X14) ◇ X9) ◇ X8)) ◇ (X13 ◇ ((X0 ◇ X1) ◇ X2)))) ◇ X11) = (X2 ◇ (X11 ◇ (((X1 ◇ X4) ◇ (X8 ◇ ((X4 ◇ X0) ◇ X9))) ◇ X10))) := superpose eq928 eq2126 -- forward demodulation 2126,928
  have eq2305 (X0 X1 X3 X4 X5 X6 X7 X8 X9 X11 X13 : G) : ((((X8 ◇ X8) ◇ X9) ◇ ((X6 ◇ ((X0 ◇ X11) ◇ (X5 ◇ ((X11 ◇ (X13 ◇ X3)) ◇ (X4 ◇ X13))))) ◇ (X9 ◇ (X0 ◇ X1)))) ◇ X7) = (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) := superpose eq966 eq2129 -- forward demodulation 2129,966
  have eq2309 (X0 X1 X3 X5 X7 X8 X9 X10 X11 X12 X13 : G) : ((((X12 ◇ X12) ◇ X13) ◇ (X0 ◇ (X13 ◇ ((X9 ◇ X3) ◇ X1)))) ◇ X11) = (X1 ◇ (X11 ◇ (X3 ◇ ((X0 ◇ (X5 ◇ ((X9 ◇ (X7 ◇ X8)) ◇ (X10 ◇ X7)))) ◇ ((X8 ◇ X10) ◇ X5))))) := superpose eq966 eq2137 -- forward demodulation 2137,966
  have eq2394 (X10 X11 : G) : (X10 ◇ (X11 ◇ X11)) = X10 := superpose eq928 eq2270 -- forward demodulation 2270,928
  have eq2397 (X0 X2 X3 X5 X6 X7 X10 : G) : (X2 ◇ (X10 ◇ (X6 ◇ X7))) = (((X2 ◇ X3) ◇ ((X0 ◇ X0) ◇ ((X3 ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)))) ◇ X10) := superpose eq2224 eq2276 -- forward demodulation 2276,2224
  have eq2404 (X1 X2 X3 X4 X5 X6 X8 X9 : G) : (((X5 ◇ X6) ◇ (X8 ◇ X1)) ◇ X9) = (((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ ((X9 ◇ (X1 ◇ X8)) ◇ (X3 ◇ X6))) := superpose eq2277 eq2287 -- forward demodulation 2287,2277
  have eq2405 (X0 X2 X3 X4 X5 X7 X9 X10 X11 X12 : G) : ((((X11 ◇ X11) ◇ X4) ◇ ((X9 ◇ (X12 ◇ X12)) ◇ ((X4 ◇ (X2 ◇ X3)) ◇ X0))) ◇ X10) = ((X3 ◇ X5) ◇ ((X10 ◇ (X7 ◇ X9)) ◇ (((X5 ◇ X2) ◇ X0) ◇ X7))) := superpose eq2277 eq2288 -- forward demodulation 2288,2277
  have eq2407 (X0 X1 X2 X4 X5 X7 X8 X10 : G) : (((X2 ◇ (X1 ◇ X4)) ◇ ((X7 ◇ (X10 ◇ X10)) ◇ (X1 ◇ X0))) ◇ X8) = (X2 ◇ ((X8 ◇ (X5 ◇ X7)) ◇ ((X4 ◇ X0) ◇ X5))) := superpose eq2277 eq2290 -- forward demodulation 2290,2277
  have eq2420 (X0 X1 X2 X4 X8 X9 X10 X11 X12 X13 X14 : G) : ((((X12 ◇ X12) ◇ X13) ◇ ((X10 ◇ (((X14 ◇ X14) ◇ X9) ◇ X8)) ◇ (X13 ◇ ((X0 ◇ X1) ◇ X2)))) ◇ X11) = (X2 ◇ (X11 ◇ ((X1 ◇ X4) ◇ (X10 ◇ (((X4 ◇ X0) ◇ X9) ◇ X8))))) := superpose eq2277 eq2303 -- forward demodulation 2303,2277
  have eq2422 (X0 X1 X3 X4 X5 X6 X7 X8 X9 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = (((X8 ◇ X8) ◇ X9) ◇ (X7 ◇ ((X9 ◇ (X0 ◇ X1)) ◇ (X6 ◇ ((X0 ◇ X11) ◇ (X5 ◇ ((X11 ◇ (X13 ◇ X3)) ◇ (X4 ◇ X13)))))))) := superpose eq2277 eq2305 -- forward demodulation 2305,2277
  have eq2426 (X0 X1 X3 X7 X8 X9 X10 X11 X12 X13 : G) : ((((X12 ◇ X12) ◇ X13) ◇ (X0 ◇ (X13 ◇ ((X9 ◇ X3) ◇ X1)))) ◇ X11) = (X1 ◇ (X11 ◇ (X3 ◇ (X0 ◇ ((X8 ◇ X10) ◇ ((X9 ◇ (X7 ◇ X8)) ◇ (X10 ◇ X7))))))) := superpose eq2224 eq2309 -- forward demodulation 2309,2224
  have eq2504 (X0 X2 X3 X5 X6 X7 X10 : G) : (X2 ◇ (X10 ◇ (X6 ◇ X7))) = ((X2 ◇ X3) ◇ (X10 ◇ (((X3 ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)) ◇ (X0 ◇ X0)))) := superpose eq2277 eq2397 -- forward demodulation 2397,2277
  have eq2511 (X1 X2 X3 X4 X5 X6 X8 X9 : G) : (((X5 ◇ X6) ◇ (X8 ◇ X1)) ◇ X9) = ((X2 ◇ X2) ◇ (((X9 ◇ (X1 ◇ X8)) ◇ (X3 ◇ X6)) ◇ ((X5 ◇ X4) ◇ (X3 ◇ X4)))) := superpose eq2277 eq2404 -- forward demodulation 2404,2277
  have eq2512 (X0 X2 X3 X4 X5 X9 X10 X11 X12 : G) : ((((X11 ◇ X11) ◇ X4) ◇ ((X9 ◇ (X12 ◇ X12)) ◇ ((X4 ◇ (X2 ◇ X3)) ◇ X0))) ◇ X10) = ((X3 ◇ X5) ◇ (X10 ◇ (((X5 ◇ X2) ◇ X0) ◇ X9))) := superpose eq2224 eq2405 -- forward demodulation 2405,2224
  have eq2514 (X0 X1 X2 X4 X7 X8 X10 : G) : (((X2 ◇ (X1 ◇ X4)) ◇ ((X7 ◇ (X10 ◇ X10)) ◇ (X1 ◇ X0))) ◇ X8) = (X2 ◇ (X8 ◇ ((X4 ◇ X0) ◇ X7))) := superpose eq2224 eq2407 -- forward demodulation 2407,2224
  have eq2527 (X0 X1 X2 X4 X8 X9 X10 X11 X12 X13 X14 : G) : (X2 ◇ (X11 ◇ ((X1 ◇ X4) ◇ (X10 ◇ (((X4 ◇ X0) ◇ X9) ◇ X8))))) = (((X12 ◇ X12) ◇ X13) ◇ (X11 ◇ ((X13 ◇ ((X0 ◇ X1) ◇ X2)) ◇ (X10 ◇ (((X14 ◇ X14) ◇ X9) ◇ X8))))) := superpose eq2277 eq2420 -- forward demodulation 2420,2277
  have eq2529 (X0 X1 X3 X4 X5 X6 X7 X8 X9 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = (((X8 ◇ X8) ◇ X9) ◇ (X7 ◇ (X9 ◇ ((X6 ◇ ((X0 ◇ X11) ◇ (X5 ◇ ((X11 ◇ (X13 ◇ X3)) ◇ (X4 ◇ X13))))) ◇ (X1 ◇ X0))))) := superpose eq2277 eq2422 -- forward demodulation 2422,2277
  have eq2533 (X0 X1 X3 X8 X9 X10 X11 X12 X13 : G) : ((((X12 ◇ X12) ◇ X13) ◇ (X0 ◇ (X13 ◇ ((X9 ◇ X3) ◇ X1)))) ◇ X11) = (X1 ◇ (X11 ◇ (X3 ◇ (X0 ◇ ((X8 ◇ X10) ◇ (X9 ◇ (X10 ◇ X8))))))) := superpose eq2224 eq2426 -- forward demodulation 2426,2224
  have eq2609 (X2 X3 X5 X6 X7 X10 : G) : (X2 ◇ (X10 ◇ (X6 ◇ X7))) = ((X2 ◇ X3) ◇ (X10 ◇ ((X3 ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)))) := superpose eq829 eq2504 -- forward demodulation 2504,829
  have eq2613 (X1 X3 X4 X5 X6 X8 X9 : G) : (((X5 ◇ X6) ◇ (X8 ◇ X1)) ◇ X9) = (((X5 ◇ X4) ◇ (X3 ◇ X4)) ◇ ((X9 ◇ (X1 ◇ X8)) ◇ (X3 ◇ X6))) := superpose eq378 eq2511 -- forward demodulation 2511,378
  have eq2614 (X0 X2 X3 X4 X5 X9 X10 X11 X12 : G) : ((X3 ◇ X5) ◇ (X10 ◇ (((X5 ◇ X2) ◇ X0) ◇ X9))) = (((X11 ◇ X11) ◇ X4) ◇ (X10 ◇ (((X4 ◇ (X2 ◇ X3)) ◇ X0) ◇ (X9 ◇ (X12 ◇ X12))))) := superpose eq2277 eq2512 -- forward demodulation 2512,2277
  have eq2616 (X0 X1 X2 X4 X7 X8 X10 : G) : (X2 ◇ (X8 ◇ ((X4 ◇ X0) ◇ X7))) = ((X2 ◇ (X1 ◇ X4)) ◇ (X8 ◇ ((X1 ◇ X0) ◇ (X7 ◇ (X10 ◇ X10))))) := superpose eq2277 eq2514 -- forward demodulation 2514,2277
  have eq2627 (X0 X1 X2 X4 X8 X9 X10 X11 X12 X13 X14 : G) : (X2 ◇ (X11 ◇ ((X1 ◇ X4) ◇ (X10 ◇ (((X4 ◇ X0) ◇ X9) ◇ X8))))) = (((X12 ◇ X12) ◇ X13) ◇ (X11 ◇ (X13 ◇ ((X10 ◇ (((X14 ◇ X14) ◇ X9) ◇ X8)) ◇ (X2 ◇ (X0 ◇ X1)))))) := superpose eq2277 eq2527 -- forward demodulation 2527,2277
  have eq2629 (X0 X1 X3 X4 X5 X6 X7 X8 X9 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = (((X8 ◇ X8) ◇ X9) ◇ (X7 ◇ (X9 ◇ (X6 ◇ ((X1 ◇ X0) ◇ ((X5 ◇ ((X11 ◇ (X13 ◇ X3)) ◇ (X4 ◇ X13))) ◇ (X0 ◇ X11))))))) := superpose eq2277 eq2529 -- forward demodulation 2529,2277
  have eq2633 (X0 X1 X3 X8 X9 X10 X11 X12 X13 : G) : (X1 ◇ (X11 ◇ (X3 ◇ (X0 ◇ ((X8 ◇ X10) ◇ (X9 ◇ (X10 ◇ X8))))))) = (((X12 ◇ X12) ◇ X13) ◇ (X11 ◇ ((X13 ◇ ((X9 ◇ X3) ◇ X1)) ◇ X0))) := superpose eq2277 eq2533 -- forward demodulation 2533,2277
  have eq2696 (X2 X3 X6 X7 X10 : G) : (X2 ◇ (X10 ◇ (X6 ◇ X7))) = ((X2 ◇ X3) ◇ (X10 ◇ (X3 ◇ (X7 ◇ X6)))) := superpose eq2224 eq2609 -- forward demodulation 2609,2224
  have eq2700 (X1 X3 X4 X5 X6 X8 X9 : G) : (((X5 ◇ X6) ◇ (X8 ◇ X1)) ◇ X9) = ((X5 ◇ X4) ◇ (((X9 ◇ (X1 ◇ X8)) ◇ (X3 ◇ X6)) ◇ (X4 ◇ X3))) := superpose eq2277 eq2613 -- forward demodulation 2613,2277
  have eq2701 (X0 X2 X3 X4 X5 X9 X10 X11 : G) : ((X3 ◇ X5) ◇ (X10 ◇ (((X5 ◇ X2) ◇ X0) ◇ X9))) = (((X11 ◇ X11) ◇ X4) ◇ (X10 ◇ (((X4 ◇ (X2 ◇ X3)) ◇ X0) ◇ X9))) := superpose eq829 eq2614 -- forward demodulation 2614,829
  have eq2703 (X0 X1 X2 X4 X7 X8 X10 : G) : (X2 ◇ (X8 ◇ ((X4 ◇ X0) ◇ X7))) = (X2 ◇ ((X8 ◇ ((X1 ◇ X0) ◇ (X7 ◇ (X10 ◇ X10)))) ◇ (X4 ◇ X1))) := superpose eq2277 eq2616 -- forward demodulation 2616,2277
  have eq2714 (X0 X1 X2 X4 X8 X9 X10 X11 X12 X13 X14 : G) : (X2 ◇ (X11 ◇ ((X1 ◇ X4) ◇ (X10 ◇ (((X4 ◇ X0) ◇ X9) ◇ X8))))) = (((X12 ◇ X12) ◇ X13) ◇ (X11 ◇ (X13 ◇ (X10 ◇ ((X2 ◇ (X0 ◇ X1)) ◇ (X8 ◇ ((X14 ◇ X14) ◇ X9))))))) := superpose eq2277 eq2627 -- forward demodulation 2627,2277
  have eq2716 (X0 X1 X3 X4 X5 X6 X7 X8 X9 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = (((X8 ◇ X8) ◇ X9) ◇ (X7 ◇ (X9 ◇ (X6 ◇ ((X1 ◇ X0) ◇ (X5 ◇ ((X0 ◇ X11) ◇ ((X4 ◇ X13) ◇ (X11 ◇ (X13 ◇ X3)))))))))) := superpose eq2277 eq2629 -- forward demodulation 2629,2277
  have eq2719 (X0 X1 X3 X8 X9 X10 X11 X12 X13 : G) : (X1 ◇ (X11 ◇ (X3 ◇ (X0 ◇ ((X8 ◇ X10) ◇ (X9 ◇ (X10 ◇ X8))))))) = (((X12 ◇ X12) ◇ X13) ◇ (X11 ◇ (X13 ◇ (X0 ◇ (X1 ◇ (X9 ◇ X3)))))) := superpose eq2277 eq2633 -- forward demodulation 2633,2277
  have eq2774 (X1 X4 X5 X6 X8 X9 : G) : (((X5 ◇ X6) ◇ (X8 ◇ X1)) ◇ X9) = ((X5 ◇ X4) ◇ ((X9 ◇ (X1 ◇ X8)) ◇ (X4 ◇ X6))) := superpose eq2224 eq2700 -- forward demodulation 2700,2224
  have eq2775 (X0 X2 X3 X4 X5 X9 X10 X11 : G) : ((X3 ◇ X5) ◇ (X10 ◇ (((X5 ◇ X2) ◇ X0) ◇ X9))) = (((X11 ◇ X11) ◇ X4) ◇ (X10 ◇ ((X4 ◇ (X0 ◇ (X3 ◇ X2))) ◇ X9))) := superpose eq2277 eq2701 -- forward demodulation 2701,2277
  have eq2777 (X0 X1 X2 X4 X7 X8 X10 : G) : (X2 ◇ (X8 ◇ ((X4 ◇ X0) ◇ X7))) = (X2 ◇ (X8 ◇ ((X4 ◇ X1) ◇ ((X7 ◇ (X10 ◇ X10)) ◇ (X1 ◇ X0))))) := superpose eq2277 eq2703 -- forward demodulation 2703,2277
  have eq2787 (X0 X1 X2 X4 X8 X9 X10 X11 X12 X14 : G) : (X2 ◇ (X11 ◇ ((X1 ◇ X4) ◇ (X10 ◇ (((X4 ◇ X0) ◇ X9) ◇ X8))))) = ((X12 ◇ X12) ◇ (X11 ◇ (((X2 ◇ (X0 ◇ X1)) ◇ (X8 ◇ ((X14 ◇ X14) ◇ X9))) ◇ X10))) := superpose eq2696 eq2714 -- forward demodulation 2714,2696
  have eq2789 (X0 X1 X3 X4 X5 X6 X7 X8 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = ((X8 ◇ X8) ◇ (X7 ◇ (((X1 ◇ X0) ◇ (X5 ◇ ((X0 ◇ X11) ◇ ((X4 ◇ X13) ◇ (X11 ◇ (X13 ◇ X3)))))) ◇ X6))) := superpose eq2696 eq2716 -- forward demodulation 2716,2696
  have eq2792 (X0 X1 X3 X8 X9 X10 X11 X12 : G) : (X1 ◇ (X11 ◇ (X3 ◇ (X0 ◇ ((X8 ◇ X10) ◇ (X9 ◇ (X10 ◇ X8))))))) = ((X12 ◇ X12) ◇ (X11 ◇ ((X1 ◇ (X9 ◇ X3)) ◇ X0))) := superpose eq2696 eq2719 -- forward demodulation 2719,2696
  have eq2841 (X1 X4 X5 X6 X8 X9 : G) : (((X5 ◇ X6) ◇ (X8 ◇ X1)) ◇ X9) = ((X5 ◇ X4) ◇ (X9 ◇ ((X4 ◇ X6) ◇ (X8 ◇ X1)))) := superpose eq2277 eq2774 -- forward demodulation 2774,2277
  have eq2842 (X0 X2 X3 X4 X5 X9 X10 X11 : G) : ((X3 ◇ X5) ◇ (X10 ◇ (((X5 ◇ X2) ◇ X0) ◇ X9))) = (((X11 ◇ X11) ◇ X4) ◇ (X10 ◇ (X4 ◇ (X9 ◇ ((X3 ◇ X2) ◇ X0))))) := superpose eq2277 eq2775 -- forward demodulation 2775,2277
  have eq2844 (X0 X1 X2 X4 X7 X8 X10 : G) : (X2 ◇ (X8 ◇ ((X4 ◇ X0) ◇ X7))) = (X2 ◇ (X8 ◇ ((X4 ◇ X1) ◇ (X7 ◇ ((X1 ◇ X0) ◇ (X10 ◇ X10)))))) := superpose eq2277 eq2777 -- forward demodulation 2777,2277
  have eq2852 (X0 X1 X2 X4 X8 X9 X10 X11 X14 : G) : (X2 ◇ (X11 ◇ ((X1 ◇ X4) ◇ (X10 ◇ (((X4 ◇ X0) ◇ X9) ◇ X8))))) = ((((X2 ◇ (X0 ◇ X1)) ◇ (X8 ◇ ((X14 ◇ X14) ◇ X9))) ◇ X10) ◇ X11) := superpose eq378 eq2787 -- forward demodulation 2787,378
  have eq2854 (X0 X1 X3 X4 X5 X6 X7 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = ((((X1 ◇ X0) ◇ (X5 ◇ ((X0 ◇ X11) ◇ ((X4 ◇ X13) ◇ (X11 ◇ (X13 ◇ X3)))))) ◇ X6) ◇ X7) := superpose eq378 eq2789 -- forward demodulation 2789,378
  have eq2856 (X0 X1 X3 X8 X9 X10 X11 : G) : (X1 ◇ (X11 ◇ (X3 ◇ (X0 ◇ ((X8 ◇ X10) ◇ (X9 ◇ (X10 ◇ X8))))))) = (((X1 ◇ (X9 ◇ X3)) ◇ X0) ◇ X11) := superpose eq378 eq2792 -- forward demodulation 2792,378
  have eq2897 (X1 X4 X5 X6 X8 X9 : G) : ((X5 ◇ X4) ◇ (X9 ◇ ((X4 ◇ X6) ◇ (X8 ◇ X1)))) = ((X5 ◇ X6) ◇ (X9 ◇ (X1 ◇ X8))) := superpose eq2277 eq2841 -- forward demodulation 2841,2277
  have eq2898 (X0 X2 X3 X5 X9 X10 X11 : G) : ((X3 ◇ X5) ◇ (X10 ◇ (((X5 ◇ X2) ◇ X0) ◇ X9))) = ((X11 ◇ X11) ◇ (X10 ◇ (((X3 ◇ X2) ◇ X0) ◇ X9))) := superpose eq2696 eq2842 -- forward demodulation 2842,2696
  have eq2900 (X0 X1 X2 X4 X7 X8 : G) : (X2 ◇ (X8 ◇ ((X4 ◇ X0) ◇ X7))) = (X2 ◇ (X8 ◇ ((X4 ◇ X1) ◇ (X7 ◇ (X1 ◇ X0))))) := superpose eq829 eq2844 -- forward demodulation 2844,829
  have eq2908 (X0 X1 X2 X4 X8 X9 X10 X11 X14 : G) : (X2 ◇ (X11 ◇ ((X1 ◇ X4) ◇ (X10 ◇ (((X4 ◇ X0) ◇ X9) ◇ X8))))) = (((X2 ◇ (X0 ◇ X1)) ◇ (X10 ◇ (((X14 ◇ X14) ◇ X9) ◇ X8))) ◇ X11) := superpose eq2277 eq2852 -- forward demodulation 2852,2277
  have eq2910 (X0 X1 X3 X4 X5 X6 X7 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = (((X1 ◇ X0) ◇ (X6 ◇ (((X0 ◇ X11) ◇ ((X4 ◇ X13) ◇ (X11 ◇ (X13 ◇ X3)))) ◇ X5))) ◇ X7) := superpose eq2277 eq2854 -- forward demodulation 2854,2277
  have eq2911 (X0 X1 X3 X8 X9 X10 X11 : G) : (X1 ◇ (X11 ◇ (X3 ◇ (X0 ◇ ((X8 ◇ X10) ◇ (X9 ◇ (X10 ◇ X8))))))) = ((X1 ◇ (X0 ◇ (X3 ◇ X9))) ◇ X11) := superpose eq2277 eq2856 -- forward demodulation 2856,2277
  have eq2946 (X0 X2 X3 X5 X9 X10 : G) : ((X3 ◇ X5) ◇ (X10 ◇ (((X5 ◇ X2) ◇ X0) ◇ X9))) = ((((X3 ◇ X2) ◇ X0) ◇ X9) ◇ X10) := superpose eq378 eq2898 -- forward demodulation 2898,378
  have eq2953 (X0 X1 X2 X4 X8 X9 X10 X11 X14 : G) : (X2 ◇ (X11 ◇ ((X1 ◇ X4) ◇ (X10 ◇ (((X4 ◇ X0) ◇ X9) ◇ X8))))) = ((X2 ◇ (X0 ◇ X1)) ◇ (X11 ◇ ((((X14 ◇ X14) ◇ X9) ◇ X8) ◇ X10))) := superpose eq2277 eq2908 -- forward demodulation 2908,2277
  have eq2955 (X0 X1 X3 X4 X5 X6 X7 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = ((X1 ◇ X0) ◇ (X7 ◇ ((((X0 ◇ X11) ◇ ((X4 ◇ X13) ◇ (X11 ◇ (X13 ◇ X3)))) ◇ X5) ◇ X6))) := superpose eq2277 eq2910 -- forward demodulation 2910,2277
  have eq2956 (X0 X1 X3 X8 X9 X10 X11 : G) : (X1 ◇ (X11 ◇ (X3 ◇ (X0 ◇ ((X8 ◇ X10) ◇ (X9 ◇ (X10 ◇ X8))))))) = (X1 ◇ (X11 ◇ ((X3 ◇ X9) ◇ X0))) := superpose eq2277 eq2911 -- forward demodulation 2911,2277
  have eq2989 (X0 X1 X2 X4 X8 X9 X10 X11 X14 : G) : (X2 ◇ (X11 ◇ ((X1 ◇ X4) ◇ (X10 ◇ (((X4 ◇ X0) ◇ X9) ◇ X8))))) = (X2 ◇ ((X11 ◇ ((((X14 ◇ X14) ◇ X9) ◇ X8) ◇ X10)) ◇ (X1 ◇ X0))) := superpose eq2277 eq2953 -- forward demodulation 2953,2277
  have eq2991 (X0 X1 X3 X4 X5 X6 X7 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = ((X1 ◇ X0) ◇ (X7 ◇ (((X0 ◇ X11) ◇ (X5 ◇ ((X11 ◇ (X13 ◇ X3)) ◇ (X4 ◇ X13)))) ◇ X6))) := superpose eq2277 eq2955 -- forward demodulation 2955,2277
  have eq2992 (X0 X1 X3 X8 X9 X11 : G) : (X1 ◇ (X11 ◇ ((X3 ◇ X9) ◇ X0))) = (X1 ◇ (X11 ◇ (X3 ◇ (X0 ◇ ((X8 ◇ X8) ◇ X9))))) := superpose eq2900 eq2956 -- forward demodulation 2956,2900
  have eq3017 (X0 X1 X2 X4 X8 X9 X10 X11 X14 : G) : (X2 ◇ (X11 ◇ ((X1 ◇ X4) ◇ (X10 ◇ (((X4 ◇ X0) ◇ X9) ◇ X8))))) = (X2 ◇ (X11 ◇ ((X1 ◇ X0) ◇ (X10 ◇ (((X14 ◇ X14) ◇ X9) ◇ X8))))) := superpose eq2277 eq2989 -- forward demodulation 2989,2277
  have eq3019 (X1 X3 X4 X5 X6 X7 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = ((((X1 ◇ X11) ◇ (X5 ◇ ((X11 ◇ (X13 ◇ X3)) ◇ (X4 ◇ X13)))) ◇ X6) ◇ X7) := superpose eq2946 eq2991 -- forward demodulation 2991,2946
  have eq3040 (X0 X1 X2 X8 X9 X10 X11 X14 : G) : (X2 ◇ (X11 ◇ ((X1 ◇ X0) ◇ (X10 ◇ (((X14 ◇ X14) ◇ X9) ◇ X8))))) = (X2 ◇ (X11 ◇ ((((X1 ◇ X0) ◇ X9) ◇ X8) ◇ X10))) := superpose eq2946 eq3017 -- forward demodulation 3017,2946
  have eq3042 (X1 X3 X4 X5 X6 X7 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = (((X1 ◇ X11) ◇ (X6 ◇ (((X11 ◇ (X13 ◇ X3)) ◇ (X4 ◇ X13)) ◇ X5))) ◇ X7) := superpose eq2277 eq3019 -- forward demodulation 3019,2277
  have eq3060 (X1 X3 X4 X5 X6 X7 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = ((X1 ◇ X11) ◇ (X7 ◇ ((((X11 ◇ (X13 ◇ X3)) ◇ (X4 ◇ X13)) ◇ X5) ◇ X6))) := superpose eq2277 eq3042 -- forward demodulation 3042,2277
  have eq3075 (X1 X3 X4 X5 X6 X7 X11 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = ((X1 ◇ X11) ◇ (X7 ◇ (((X11 ◇ (X13 ◇ X3)) ◇ (X5 ◇ (X13 ◇ X4))) ◇ X6))) := superpose eq2277 eq3060 -- forward demodulation 3060,2277
  have eq3088 (X1 X3 X4 X5 X6 X7 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = ((((X1 ◇ (X13 ◇ X3)) ◇ (X5 ◇ (X13 ◇ X4))) ◇ X6) ◇ X7) := superpose eq2946 eq3075 -- forward demodulation 3075,2946
  have eq3095 (X1 X3 X4 X5 X6 X7 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = (((X1 ◇ (X13 ◇ X3)) ◇ (X6 ◇ ((X13 ◇ X4) ◇ X5))) ◇ X7) := superpose eq2277 eq3088 -- forward demodulation 3088,2277
  have eq3101 (X1 X3 X4 X5 X6 X7 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = ((X1 ◇ (X13 ◇ X3)) ◇ (X7 ◇ (((X13 ◇ X4) ◇ X5) ◇ X6))) := superpose eq2277 eq3095 -- forward demodulation 3095,2277
  have eq3106 (X1 X3 X4 X5 X6 X7 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = (X1 ◇ ((X7 ◇ (((X13 ◇ X4) ◇ X5) ◇ X6)) ◇ (X3 ◇ X13))) := superpose eq2277 eq3101 -- forward demodulation 3101,2277
  have eq3109 (X1 X3 X4 X5 X6 X7 X13 : G) : (X1 ◇ (X7 ◇ (((X3 ◇ X4) ◇ X5) ◇ X6))) = (X1 ◇ (X7 ◇ ((X3 ◇ X13) ◇ (X6 ◇ ((X13 ◇ X4) ◇ X5))))) := superpose eq2277 eq3106 -- forward demodulation 3106,2277
  have eq3131 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ (X4 ◇ X0)) ◇ (X1 ◇ X4)) := superpose eq2394 eq6 -- superposition 6,2394
  have eq3174 (X2 X3 : G) : (X2 ◇ X2) = (X3 ◇ X3) := superpose eq948 eq3131 -- forward demodulation 3131,948
  have eq3321 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq3174 eq7 -- superposition 7,3174
  have eq3350 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq928 eq3321 -- forward demodulation 3321,928
  have eq3470 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)))) ◇ X7) ◇ sK0) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)))) ◇ X7) ◇ sK1))) := superpose eq20 eq3350 -- superposition 3350,20
  have eq3474 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK1))) := superpose eq2277 eq3470 -- forward demodulation 3470,2277
  have eq3475 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK1 ◇ ((((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)) ◇ X7))))) := superpose eq2277 eq3474 -- forward demodulation 3474,2277
  have eq3476 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK1 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X7 ◇ (X3 ◇ X2))))))) := superpose eq2277 eq3475 -- forward demodulation 3475,2277
  have eq3477 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X7 ◇ (X3 ◇ X2))) ◇ sK1))) := superpose eq3040 eq3476 -- forward demodulation 3476,3040
  have eq3478 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (sK1 ◇ ((X3 ◇ X2) ◇ X7))))) := superpose eq2277 eq3477 -- forward demodulation 3477,2277
  have eq3479 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((sK1 ◇ ((X3 ◇ X2) ◇ X7)) ◇ (X1 ◇ ((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7)))))))) := superpose eq2277 eq3478 -- forward demodulation 3478,2277
  have eq3480 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ (((X0 ◇ X0) ◇ ((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7)))) ◇ (sK1 ◇ ((X3 ◇ X2) ◇ X7))))) := superpose eq2900 eq3479 -- forward demodulation 3479,2900
  have eq3481 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ ((X0 ◇ X0) ◇ ((sK1 ◇ ((X3 ◇ X2) ◇ X7)) ◇ (((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7)) ◇ (X3 ◇ X5)))))) := superpose eq2277 eq3480 -- forward demodulation 3480,2277
  have eq3482 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ ((((X0 ◇ X0) ◇ ((X5 ◇ X2) ◇ X7)) ◇ (X3 ◇ X5)) ◇ (sK1 ◇ ((X3 ◇ X2) ◇ X7))))) := superpose eq3040 eq3481 -- forward demodulation 3481,3040
  have eq3483 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ (((X0 ◇ X0) ◇ ((X5 ◇ X2) ◇ X7)) ◇ ((sK1 ◇ ((X3 ◇ X2) ◇ X7)) ◇ (X5 ◇ X3))))) := superpose eq2277 eq3482 -- forward demodulation 3482,2277
  have eq3484 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ ((X0 ◇ X0) ◇ (((sK1 ◇ ((X3 ◇ X2) ◇ X7)) ◇ (X5 ◇ X3)) ◇ (X7 ◇ (X5 ◇ X2)))))) := superpose eq2277 eq3483 -- forward demodulation 3483,2277
  have eq3485 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ ((X7 ◇ (X5 ◇ X2)) ◇ ((sK1 ◇ ((X3 ◇ X2) ◇ X7)) ◇ (X5 ◇ X3))))) := superpose eq378 eq3484 -- forward demodulation 3484,378
  have eq3486 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ (X7 ◇ (((sK1 ◇ ((X3 ◇ X2) ◇ X7)) ◇ (X5 ◇ X3)) ◇ (X2 ◇ X5))))) := superpose eq2277 eq3485 -- forward demodulation 3485,2277
  have eq3487 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ (X7 ◇ ((sK1 ◇ ((X3 ◇ X2) ◇ X7)) ◇ (X2 ◇ X3))))) := superpose eq2224 eq3486 -- forward demodulation 3486,2224
  have eq3488 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ (X7 ◇ (sK1 ◇ ((X2 ◇ X3) ◇ (X7 ◇ (X3 ◇ X2))))))) := superpose eq2277 eq3487 -- forward demodulation 3487,2277
  have eq3489 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ (X7 ◇ (sK1 ◇ ((X2 ◇ X2) ◇ X7))))) := superpose eq2900 eq3488 -- forward demodulation 3488,2900
  have eq3490 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (X7 ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)))) ◇ sK0) ◇ ((X7 ◇ X7) ◇ sK1))) := superpose eq2992 eq3489 -- forward demodulation 3489,2992
  have eq3491 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ ((((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)) ◇ X7))) ◇ ((X7 ◇ X7) ◇ sK1))) := superpose eq2277 eq3490 -- forward demodulation 3490,2277
  have eq3492 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X7 ◇ X7) ◇ sK1) ◇ (((((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X2 ◇ X3)) ◇ X7) ◇ sK0)))) := superpose eq2277 eq3491 -- forward demodulation 3491,2277
  have eq3493 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X7 ◇ X7) ◇ sK1) ◇ ((((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (X7 ◇ (X3 ◇ X2))) ◇ sK0)))) := superpose eq2277 eq3492 -- forward demodulation 3492,2277
  have eq3494 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X7 ◇ X7) ◇ sK1) ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))) ◇ X1)) ◇ (sK0 ◇ ((X3 ◇ X2) ◇ X7)))))) := superpose eq2277 eq3493 -- forward demodulation 3493,2277
  have eq3495 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X7 ◇ X7) ◇ sK1) ◇ ((X4 ◇ X4) ◇ ((sK0 ◇ ((X3 ◇ X2) ◇ X7)) ◇ (X1 ◇ ((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7))))))))) := superpose eq2277 eq3494 -- forward demodulation 3494,2277
  have eq3496 (X0 X1 X2 X3 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X7 ◇ X7) ◇ sK1) ◇ ((X1 ◇ ((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7)))) ◇ (sK0 ◇ ((X3 ◇ X2) ◇ X7)))))) := superpose eq378 eq3495 -- forward demodulation 3495,378
  have eq3497 (X0 X2 X3 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ ((X3 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7)))) ◇ (((X7 ◇ X7) ◇ sK1) ◇ (((X3 ◇ X2) ◇ X7) ◇ sK0)))) := superpose eq2897 eq3496 -- forward demodulation 3496,2897
  have eq3498 (X0 X2 X3 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ ((((X7 ◇ X7) ◇ sK1) ◇ (((X3 ◇ X2) ◇ X7) ◇ sK0)) ◇ (((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7)) ◇ (X3 ◇ X5))))) := superpose eq2277 eq3497 -- forward demodulation 3497,2277
  have eq3499 (X2 X3 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7)) ◇ (X3 ◇ X5)) ◇ (((X7 ◇ X7) ◇ sK1) ◇ (((X3 ◇ X2) ◇ X7) ◇ sK0)))) := superpose eq378 eq3498 -- forward demodulation 3498,378
  have eq3500 (X2 X3 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((X6 ◇ X6) ◇ ((X5 ◇ X2) ◇ X7)) ◇ ((((X7 ◇ X7) ◇ sK1) ◇ (((X3 ◇ X2) ◇ X7) ◇ sK0)) ◇ (X5 ◇ X3)))) := superpose eq2277 eq3499 -- forward demodulation 3499,2277
  have eq3501 (X2 X3 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((X6 ◇ X6) ◇ (((((X7 ◇ X7) ◇ sK1) ◇ (((X3 ◇ X2) ◇ X7) ◇ sK0)) ◇ (X5 ◇ X3)) ◇ (X7 ◇ (X5 ◇ X2))))) := superpose eq2277 eq3500 -- forward demodulation 3500,2277
  have eq3502 (X2 X3 X5 X7 : G) : sK0 ≠ (sK1 ◇ ((X7 ◇ (X5 ◇ X2)) ◇ ((((X7 ◇ X7) ◇ sK1) ◇ (((X3 ◇ X2) ◇ X7) ◇ sK0)) ◇ (X5 ◇ X3)))) := superpose eq378 eq3501 -- forward demodulation 3501,378
  have eq3503 (X2 X3 X5 X7 : G) : sK0 ≠ (sK1 ◇ (X7 ◇ (((((X7 ◇ X7) ◇ sK1) ◇ (((X3 ◇ X2) ◇ X7) ◇ sK0)) ◇ (X5 ◇ X3)) ◇ (X2 ◇ X5)))) := superpose eq2277 eq3502 -- forward demodulation 3502,2277
  have eq3504 (X2 X3 X7 : G) : sK0 ≠ (sK1 ◇ (X7 ◇ ((((X7 ◇ X7) ◇ sK1) ◇ (((X3 ◇ X2) ◇ X7) ◇ sK0)) ◇ (X2 ◇ X3)))) := superpose eq2224 eq3503 -- forward demodulation 3503,2224
  have eq3505 (X2 X3 X7 : G) : sK0 ≠ (sK1 ◇ (X7 ◇ (((X7 ◇ X7) ◇ sK1) ◇ ((X2 ◇ X3) ◇ (sK0 ◇ ((X3 ◇ X2) ◇ X7)))))) := superpose eq2277 eq3504 -- forward demodulation 3504,2277
  have eq3506 (X2 X7 : G) : sK0 ≠ (sK1 ◇ (X7 ◇ (((X7 ◇ X7) ◇ sK1) ◇ (((X2 ◇ X2) ◇ X7) ◇ sK0)))) := superpose eq3109 eq3505 -- forward demodulation 3505,3109
  have eq3516 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1))) ◇ ((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK1) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ sK0)))) := superpose eq376 eq3506 -- superposition 3506,376
  have eq3567 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK1) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ sK0)) ◇ ((X1 ◇ X1) ◇ X0)))) := superpose eq2277 eq3516 -- forward demodulation 3516,2277
  have eq3590 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ ((((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK1) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ sK0)) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X1 ◇ X1)))) := superpose eq2277 eq3567 -- forward demodulation 3567,2277
  have eq3613 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ (((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK1) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ sK0)) ◇ ((X1 ◇ X1) ◇ X0)))) := superpose eq829 eq3590 -- forward demodulation 3590,829
  have eq3633 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ ((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK1) ◇ (((X1 ◇ X1) ◇ X0) ◇ (sK0 ◇ ((X2 ◇ X2) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1))))))))) := superpose eq2277 eq3613 -- forward demodulation 3613,2277
  have eq3653 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ ((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK1) ◇ ((((X1 ◇ X1) ◇ X0) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1)))) ◇ sK0)))) := superpose eq2992 eq3633 -- forward demodulation 3633,2992
  have eq3673 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ ((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK1) ◇ (((X1 ◇ X1) ◇ X0) ◇ (sK0 ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1)))))))) := superpose eq2277 eq3653 -- forward demodulation 3653,2277
  have eq3692 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ ((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK1) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1))) ◇ sK0)))) := superpose eq3109 eq3673 -- forward demodulation 3673,3109
  have eq3711 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ ((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (sK0 ◇ ((X1 ◇ X1) ◇ X0)))))) := superpose eq2277 eq3692 -- forward demodulation 3692,2277
  have eq3728 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ ((((X0 ◇ (X1 ◇ X1)) ◇ X0) ◇ sK1) ◇ (((X1 ◇ X1) ◇ X0) ◇ sK0)))) := superpose eq2900 eq3711 -- forward demodulation 3711,2900
  have eq3745 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ (((X0 ◇ (X0 ◇ (X1 ◇ X1))) ◇ sK1) ◇ (((X1 ◇ X1) ◇ X0) ◇ sK0)))) := superpose eq2277 eq3728 -- forward demodulation 3728,2277
  have eq3760 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ ((X0 ◇ (sK1 ◇ ((X1 ◇ X1) ◇ X0))) ◇ (((X1 ◇ X1) ◇ X0) ◇ sK0)))) := superpose eq2277 eq3745 -- forward demodulation 3745,2277
  have eq3774 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ (X0 ◇ ((((X1 ◇ X1) ◇ X0) ◇ sK0) ◇ (((X1 ◇ X1) ◇ X0) ◇ sK1))))) := superpose eq2277 eq3760 -- forward demodulation 3760,2277
  have eq6383 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ ((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ X2) ◇ sK1) ◇ X1)))) ◇ ((((X5 ◇ X5) ◇ (X2 ◇ X2)) ◇ sK0) ◇ (((X5 ◇ X5) ◇ (X2 ◇ X2)) ◇ sK1))) := superpose eq20 eq3774 -- superposition 3774,20
  have eq6384 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (((X0 ◇ X0) ◇ X1) ◇ (((((X5 ◇ X5) ◇ (X2 ◇ X2)) ◇ sK0) ◇ (((X5 ◇ X5) ◇ (X2 ◇ X2)) ◇ sK1)) ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X2) ◇ sK1) ◇ X1)) ◇ (X2 ◇ X3)))) := superpose eq2277 eq6383 -- forward demodulation 6383,2277
  have eq6405 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (((X0 ◇ X0) ◇ X1) ◇ ((((X5 ◇ X5) ◇ (X2 ◇ X2)) ◇ sK0) ◇ ((((X4 ◇ X4) ◇ (((X3 ◇ X2) ◇ sK1) ◇ X1)) ◇ (X2 ◇ X3)) ◇ (sK1 ◇ ((X5 ◇ X5) ◇ (X2 ◇ X2)))))) := superpose eq2277 eq6384 -- forward demodulation 6384,2277
  have eq6426 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (((X0 ◇ X0) ◇ X1) ◇ ((((X5 ◇ X5) ◇ (X2 ◇ X2)) ◇ sK0) ◇ (((((X4 ◇ X4) ◇ (((X3 ◇ X2) ◇ sK1) ◇ X1)) ◇ (X2 ◇ X3)) ◇ (X2 ◇ X2)) ◇ sK1))) := superpose eq2992 eq6405 -- forward demodulation 6405,2992
  have eq6444 (X0 X1 X2 X5 : G) : sK0 ≠ (((X0 ◇ X0) ◇ X1) ◇ ((((X5 ◇ X5) ◇ (X2 ◇ X2)) ◇ sK0) ◇ X1)) := superpose eq954 eq6426 -- forward demodulation 6426,954
  have eq6462 (X0 X2 X5 : G) : sK0 ≠ ((X0 ◇ X0) ◇ (((X5 ◇ X5) ◇ (X2 ◇ X2)) ◇ sK0)) := superpose eq928 eq6444 -- forward demodulation 6444,928
  have eq6479 (X5 : G) : sK0 ≠ (sK0 ◇ (X5 ◇ X5)) := superpose eq376 eq6462 -- forward demodulation 6462,376
  subsumption eq6479 eq2394

theorem Equation42323216_implies_Equation126414357 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation126414357 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation129417142 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation129417142 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation129421079_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation129421079 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ X3) ◇ (X2 ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0))) ◇ (X0 ◇ X3)) ◇ X4) ◇ ((X2 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0))) ◇ X4)) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X4)) ◇ X5)) ◇ (X3 ◇ X4)) ◇ X0) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq14 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (((X3 ◇ X3) ◇ X4) ◇ X5)) ◇ X6)) ◇ X0)) ◇ (X4 ◇ X6))) ◇ X7)) ◇ X5) ◇ X0) = X7 := superpose eq9 eq6 -- superposition 6,9
  have eq26 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X0) ◇ X0)) = ((X0 ◇ X2) ◇ ((X0 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X0) ◇ X0))) ◇ X2)) := superpose eq6 eq8 -- superposition 8,6
  have eq55 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X1)) ◇ X2)) ◇ X3) ◇ (((X1 ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X1))) ◇ X1) ◇ X3)) = X2 := superpose eq26 eq6 -- superposition 6,26
  have eq59 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X2) = ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X3) ◇ (X2 ◇ X3)) := superpose eq26 eq6 -- superposition 6,26
  have eq62 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) ◇ (X2 ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)))) = X3 := superpose eq26 eq6 -- superposition 6,26
  have eq71 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X3)) ◇ X4)) ◇ ((X1 ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X1))) ◇ X3)) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X1))) = X4 := superpose eq26 eq6 -- superposition 6,26
  have eq194 (X0 X1 X2 X3 : G) : (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))))) ◇ (X2 ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))))))) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ X2) ◇ X3)))) = X3 := superpose eq59 eq62 -- superposition 62,59
  have eq212 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = (X0 ◇ ((X2 ◇ X2) ◇ (X3 ◇ (((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)))) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0))))) := superpose eq62 eq6 -- superposition 6,62
  have eq229 (X0 X1 X2 X3 : G) : (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))))) ◇ (X2 ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))))) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ X2) ◇ X3)))) = X3 := superpose eq59 eq194 -- forward demodulation 194,59
  have eq230 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (X2 ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))))) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ X2) ◇ X3)))) = X3 := superpose eq59 eq229 -- forward demodulation 229,59
  have eq231 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (X2 ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ X2) ◇ X3)))) = X3 := superpose eq59 eq230 -- forward demodulation 230,59
  have eq233 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) = (X2 ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (X3 ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))))))) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ X3) ◇ X2))))) := superpose eq59 eq212 -- superposition 212,59
  have eq286 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X1) ◇ X1))) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X4 ◇ (((X0 ◇ X0) ◇ ((X5 ◇ X5) ◇ (((X5 ◇ X5) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ (((X0 ◇ X0) ◇ X4) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X1) ◇ X1)) ◇ X3)))))))) = X3 := superpose eq212 eq55 -- superposition 55,212
  have eq291 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ X0) ◇ (X6 ◇ (((X0 ◇ X0) ◇ ((X7 ◇ X7) ◇ (((X7 ◇ X7) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ (((X0 ◇ X0) ◇ X6) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4)) ◇ X5)))))) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X3 ◇ X5)) ◇ X4) := superpose eq212 eq9 -- superposition 9,212
  have eq294 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X1) ◇ X1))) ◇ X1) ◇ ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X3)) ◇ X1))) = X3 := superpose eq291 eq286 -- forward demodulation 286,291
  have eq299 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) = (X2 ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (X3 ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))))) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ X3) ◇ X2))))) := superpose eq59 eq233 -- forward demodulation 233,59
  have eq300 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) = (X2 ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (X3 ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))))) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ X3) ◇ X2))))) := superpose eq59 eq299 -- forward demodulation 299,59
  have eq301 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) = (X2 ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (X3 ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) ◇ X3) ◇ X2))))) := superpose eq59 eq300 -- forward demodulation 300,59
  have eq302 (X0 X1 X2 : G) : (X2 ◇ X2) = (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) := superpose eq231 eq301 -- forward demodulation 301,231
  have eq454 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq302 eq302 -- superposition 302,302
  have eq761 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X3) ◇ ((X1 ◇ X1) ◇ X3)) = X2 := superpose eq454 eq6 -- superposition 6,454
  have eq776 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X2) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X3) ◇ (X2 ◇ X3)) := superpose eq454 eq6 -- superposition 6,454
  have eq1008 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X2) = (((X0 ◇ X0) ◇ X3) ◇ (X2 ◇ X3)) := superpose eq454 eq776 -- superposition 776,454
  have eq1016 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))) := superpose eq454 eq776 -- superposition 776,454
  have eq1080 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X2 ◇ X2)) = ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X3) ◇ ((((X0 ◇ X0) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))) ◇ X3)) := superpose eq776 eq761 -- superposition 761,776
  have eq1100 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((X0 ◇ X0) ◇ (X3 ◇ X3))) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X4) ◇ ((X2 ◇ X2) ◇ X4)) := superpose eq776 eq761 -- superposition 761,776
  have eq1172 (X0 X1 X3 : G) : (X1 ◇ ((X0 ◇ X0) ◇ (X3 ◇ X3))) = X1 := superpose eq761 eq1100 -- forward demodulation 1100,761
  have eq1174 (X0 X2 : G) : ((X0 ◇ X0) ◇ (X2 ◇ X2)) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2)))) := superpose eq776 eq1080 -- forward demodulation 1080,776
  have eq1198 (X0 X2 : G) : ((X0 ◇ X0) ◇ (X2 ◇ X2)) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))) := superpose eq1016 eq1174 -- forward demodulation 1174,1016
  have eq1216 (X0 X2 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq1172 eq1198 -- forward demodulation 1198,1172
  have eq1268 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq454 eq1172 -- superposition 1172,454
  have eq1343 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X3)) ◇ (((X1 ◇ X1) ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ (X2 ◇ X2))) ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) = X3 := superpose eq1172 eq71 -- superposition 71,1172
  have eq1355 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X3 ◇ X3)) = X2 := superpose eq1172 eq761 -- superposition 761,1172
  have eq1384 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ (((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X3 ◇ X3)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X4)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))))) = X4 := superpose eq1172 eq294 -- superposition 294,1172
  have eq1443 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ (((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X3 ◇ X3)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X4)))) = X4 := superpose eq1172 eq1384 -- forward demodulation 1384,1172
  have eq1478 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X3)) ◇ (((X1 ◇ X1) ◇ ((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ (X1 ◇ X1)))) ◇ (X2 ◇ X2))) ◇ ((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ (X1 ◇ X1)))) = X3 := superpose eq1216 eq1343 -- forward demodulation 1343,1216
  have eq1547 (X0 X1 X3 X4 : G) : ((X3 ◇ X3) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1)))) ◇ (X1 ◇ X1)) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X3 ◇ X3)) ◇ ((X1 ◇ X1) ◇ X4)))) = X4 := superpose eq1216 eq1443 -- forward demodulation 1443,1216
  have eq1570 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X3)) ◇ (((X1 ◇ X1) ◇ (X4 ◇ X4)) ◇ (X2 ◇ X2))) ◇ (X4 ◇ X4)) = X3 := superpose eq1172 eq1478 -- forward demodulation 1478,1172
  have eq1593 (X0 X1 X3 X4 : G) : ((X3 ◇ X3) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1)))) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X4)))) = X4 := superpose eq1216 eq1547 -- forward demodulation 1547,1216
  have eq1609 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X3)) ◇ (((X1 ◇ X1) ◇ (X4 ◇ X4)) ◇ (X2 ◇ X2))) = X3 := superpose eq1268 eq1570 -- forward demodulation 1570,1268
  have eq1628 (X0 X1 X3 X4 : G) : ((X3 ◇ X3) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1)))) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X4)))) = X4 := superpose eq1216 eq1593 -- forward demodulation 1593,1216
  have eq1640 (X0 X1 X3 X4 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X3)) ◇ ((X1 ◇ X1) ◇ (X4 ◇ X4))) = X3 := superpose eq1268 eq1609 -- forward demodulation 1609,1268
  have eq1651 (X0 X1 X3 X4 : G) : ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X4)))) = X4 := superpose eq1355 eq1628 -- forward demodulation 1628,1355
  have eq1657 (X0 X3 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X3)) = X3 := superpose eq1172 eq1640 -- forward demodulation 1640,1172
  have eq1664 (X0 X1 X3 X4 : G) : ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X4)))) = X4 := superpose eq1216 eq1651 -- forward demodulation 1651,1216
  have eq1670 (X0 X3 X4 : G) : ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X4)) = X4 := superpose eq1657 eq1664 -- forward demodulation 1664,1657
  have eq1800 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ X2)) ◇ X3) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1)))) ◇ (X1 ◇ X1)) ◇ X3)) = X2 := superpose eq1268 eq55 -- superposition 55,1268
  have eq1859 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ X2)) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X3)) = X2 := superpose eq1355 eq1800 -- forward demodulation 1800,1355
  have eq1920 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)) = X2 := superpose eq1216 eq1859 -- forward demodulation 1859,1216
  have eq1947 (X0 X2 X3 : G) : ((X2 ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)) = X2 := superpose eq1670 eq1920 -- forward demodulation 1920,1670
  have eq2789 (X0 X1 X2 : G) : (X2 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0))) = ((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0))) ◇ X0) := superpose eq6 eq1657 -- superposition 1657,6
  have eq2840 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0) = X3 := superpose eq1657 eq761 -- superposition 761,1657
  have eq2842 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = (X0 ◇ (X2 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0))) := superpose eq1657 eq776 -- superposition 776,1657
  have eq2894 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = (X0 ◇ (X2 ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq1216 eq2842 -- forward demodulation 2842,1216
  have eq2896 (X0 X1 X3 : G) : ((X3 ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0) = X3 := superpose eq1670 eq2840 -- forward demodulation 2840,1670
  have eq2925 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0))) := superpose eq1947 eq2789 -- forward demodulation 2789,1947
  have eq3358 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) ◇ (X3 ◇ X0)) ◇ X4) = (X0 ◇ ((X5 ◇ X5) ◇ ((X2 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) ◇ X4))) := superpose eq8 eq1947 -- superposition 1947,8
  have eq3556 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X2)) = ((((X1 ◇ X1) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ X2)) ◇ X0) := superpose eq1947 eq776 -- superposition 776,1947
  have eq3557 (X0 X1 X2 X4 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X2)) = (((X1 ◇ X1) ◇ ((X4 ◇ X4) ◇ X2)) ◇ X0) := superpose eq1216 eq3556 -- forward demodulation 3556,1216
  have eq3643 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) ◇ (X3 ◇ X0)) ◇ X4) = (X0 ◇ ((X5 ◇ X5) ◇ (((X1 ◇ X1) ◇ X3) ◇ X4))) := superpose eq2925 eq3358 -- forward demodulation 3358,2925
  have eq3651 (X0 X1 X2 : G) : (X2 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X2)) := superpose eq1670 eq3557 -- forward demodulation 3557,1670
  have eq3686 (X0 X1 X3 X4 X5 : G) : (X0 ◇ ((X5 ◇ X5) ◇ (((X1 ◇ X1) ◇ X3) ◇ X4))) = (((X1 ◇ X1) ◇ (X3 ◇ X0)) ◇ X4) := superpose eq1947 eq3643 -- forward demodulation 3643,1947
  have eq3712 (X0 X1 X3 X4 X5 : G) : (X0 ◇ ((X5 ◇ X5) ◇ (((X1 ◇ X1) ◇ X3) ◇ X4))) = ((X0 ◇ X3) ◇ X4) := superpose eq3651 eq3686 -- forward demodulation 3686,3651
  have eq3729 (X0 X1 X3 X4 : G) : ((X0 ◇ X3) ◇ X4) = (X0 ◇ (X4 ◇ ((X1 ◇ X1) ◇ X3))) := superpose eq3651 eq3712 -- forward demodulation 3712,3651
  have eq5033 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X5))) ◇ X6)) ◇ X5)) ◇ (X3 ◇ X6))) ◇ X7)) = X7 := superpose eq2896 eq14 -- superposition 14,2896
  have eq5093 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X7 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X5))) ◇ X6)) ◇ X5)) ◇ (X3 ◇ X6)))) = X7 := superpose eq3651 eq5033 -- forward demodulation 5033,3651
  have eq5181 (X1 X2 X3 X4 X5 X6 X7 : G) : (X7 ◇ ((X3 ◇ X6) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X5))) ◇ X6)) ◇ X5)))) = X7 := superpose eq3651 eq5093 -- forward demodulation 5093,3651
  have eq5232 (X1 X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X5))) ◇ X6)) ◇ X5)) ◇ (X3 ◇ X6)) = X7 := superpose eq3729 eq5181 -- forward demodulation 5181,3729
  have eq5268 (X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ ((X6 ◇ ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X5)))) ◇ X5)) ◇ (X3 ◇ X6)) = X7 := superpose eq3651 eq5232 -- forward demodulation 5232,3651
  have eq5295 (X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ ((X6 ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X2 ◇ X2) ◇ X3))) ◇ X5)) ◇ (X3 ◇ X6)) = X7 := superpose eq3651 eq5268 -- forward demodulation 5268,3651
  have eq5313 (X3 X4 X5 X6 X7 : G) : ((X7 ◇ (((X6 ◇ X3) ◇ ((X4 ◇ X4) ◇ X5)) ◇ X5)) ◇ (X3 ◇ X6)) = X7 := superpose eq3729 eq5295 -- forward demodulation 5295,3729
  have eq5323 (X3 X6 X7 : G) : ((X7 ◇ (X6 ◇ X3)) ◇ (X3 ◇ X6)) = X7 := superpose eq2896 eq5313 -- forward demodulation 5313,2896
  have eq5904 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ X3) = (X0 ◇ (X3 ◇ X2)) := superpose eq6 eq5323 -- superposition 5323,6
  have eq6180 (X0 X1 X2 X3 : G) : (X0 ◇ (X3 ◇ X2)) = ((X0 ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3) := superpose eq3651 eq5904 -- forward demodulation 5904,3651
  have eq6825 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X3) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X4) ◇ (X3 ◇ X4)) := superpose eq1008 eq6 -- superposition 6,1008
  have eq6993 (X1 X2 X3 X4 : G) : (X1 ◇ X3) = (((X2 ◇ X2) ◇ (X4 ◇ X1)) ◇ (X3 ◇ X4)) := superpose eq6180 eq6825 -- forward demodulation 6825,6180
  have eq7340 (X1 X3 X4 : G) : (X1 ◇ X3) = ((X1 ◇ X4) ◇ (X3 ◇ X4)) := superpose eq3651 eq6993 -- forward demodulation 6993,3651
  have eq8631 : sK0 ≠ (sK1 ◇ (((sK1 ◇ sK1) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq7340 eq7 -- superposition 7,7340
  have eq8814 : sK0 ≠ ((sK1 ◇ sK1) ◇ ((sK1 ◇ sK1) ◇ sK0)) := superpose eq2894 eq8631 -- forward demodulation 8631,2894
  subsumption eq8814 eq1670

theorem Equation42323216_implies_Equation129421079 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation129421079 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation129427940_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation129427940 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ X0)) ◇ X3) ◇ (X2 ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X0)) = ((X0 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X0)) ◇ X4) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X0)) ◇ X4)) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X0)) ◇ X4)) ◇ X5)) ◇ (X3 ◇ X4)) ◇ X0) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq16 (X0 X1 X2 X3 X4 : G) : (X3 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X3) ◇ X0))) = ((((X1 ◇ X1) ◇ X0) ◇ X4) ◇ (X2 ◇ X4)) := superpose eq10 eq6 -- superposition 6,10
  have eq27 (X0 X1 X2 X4 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = ((X0 ◇ X4) ◇ (X2 ◇ X4)) := superpose eq9 eq9 -- superposition 9,9
  have eq41 (X0 X1 X2 X4 : G) : ((((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X4)) = X0 := superpose eq9 eq6 -- superposition 6,9
  have eq117 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ X0) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ X0))) := superpose eq27 eq7 -- superposition 7,27
  have eq178 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ (X1 ◇ sK1)) ◇ (((sK1 ◇ sK1) ◇ X0) ◇ (X1 ◇ X0)))) := superpose eq27 eq117 -- superposition 117,27
  have eq215 (X0 X1 X2 X3 X4 X5 : G) : ((((X4 ◇ X4) ◇ ((((((((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X2)) ◇ X3) ◇ (((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X2)) ◇ X3)) ◇ (((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X2)) ◇ X3)) ◇ (((((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X2)) ◇ X3) ◇ (((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X2)) ◇ X3)) ◇ (((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X2)) ◇ X3))) ◇ (((((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X2)) ◇ X3) ◇ (((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X2)) ◇ X3)) ◇ (((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X2)) ◇ X3))) ◇ X5)) ◇ (X1 ◇ X2)) ◇ X3) = X5 := superpose eq11 eq11 -- superposition 11,11
  have eq221 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ (X3 ◇ X5)) ◇ X4) = ((X1 ◇ X1) ◇ ((((((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4)) ◇ X5) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4)) ◇ X5)) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4)) ◇ X5)) ◇ (((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4)) ◇ X5) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4)) ◇ X5)) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4)) ◇ X5))) ◇ (((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4)) ◇ X5) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4)) ◇ X5)) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4)) ◇ X5))) ◇ X0)) := superpose eq6 eq11 -- superposition 11,6
  have eq257 (X1 X2 X3 X5 : G) : ((((X5 ◇ (((X1 ◇ X1) ◇ X1) ◇ X3)) ◇ X2) ◇ (X1 ◇ X2)) ◇ X3) = X5 := superpose eq221 eq215 -- forward demodulation 215,221
  have eq338 (X0 X2 X3 : G) : (X0 ◇ (X2 ◇ (((X0 ◇ X0) ◇ X0) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) = X3 := superpose eq41 eq6 -- superposition 6,41
  have eq425 (X0 X1 X2 : G) : (X0 ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X2)) = (X0 ◇ (X1 ◇ X2)) := superpose eq257 eq6 -- superposition 6,257
  have eq482 (X0 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((((((sK1 ◇ sK1) ◇ sK1) ◇ ((sK1 ◇ sK1) ◇ sK1)) ◇ ((sK1 ◇ sK1) ◇ sK1)) ◇ ((((sK1 ◇ sK1) ◇ sK1) ◇ ((sK1 ◇ sK1) ◇ sK1)) ◇ ((sK1 ◇ sK1) ◇ sK1))) ◇ ((((sK1 ◇ sK1) ◇ sK1) ◇ ((sK1 ◇ sK1) ◇ sK1)) ◇ ((sK1 ◇ sK1) ◇ sK1))) ◇ ((sK1 ◇ sK1) ◇ sK0)))) := superpose eq9 eq178 -- superposition 178,9
  have eq483 (X0 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ ((sK1 ◇ sK1) ◇ sK0)))) := superpose eq425 eq482 -- forward demodulation 482,425
  have eq835 (X0 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (((X0 ◇ X0) ◇ X0) ◇ sK0)))) := superpose eq16 eq483 -- superposition 483,16
  subsumption eq835 eq338

theorem Equation42323216_implies_Equation129427940 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation129427940 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation129428317_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation129428317 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq7 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X2) ◇ (X3 ◇ X2)) = X0 := mod_symm (h ..)
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (((X4 ◇ X4) ◇ (((X3 ◇ X3) ◇ X2) ◇ X0)) ◇ X3)) ◇ X5)) ◇ (X2 ◇ X3)) ◇ X0) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq16 (X0 X1 X2 X3 : G) : ((((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) ◇ (((X3 ◇ X3) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X0)) ◇ X2)) ◇ (X1 ◇ X0)) = X2 := superpose eq9 eq7 -- superposition 7,9
  have eq54 (X0 X1 X2 : G) : (X0 ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X1) ◇ (X2 ◇ X1))) = X0 := superpose eq16 eq7 -- superposition 7,16
  have eq57 (X0 X1 X2 X3 : G) : (X3 ◇ X2) = ((((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X2) := superpose eq16 eq9 -- superposition 9,16
  have eq111 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ X1) ◇ (X2 ◇ X1)) ◇ X3) := superpose eq57 eq9 -- superposition 9,57
  have eq129 (X3 X4 : G) : (X4 ◇ X4) = (X3 ◇ X3) := superpose eq7 eq111 -- forward demodulation 111,7
  have eq188 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = ((X0 ◇ X0) ◇ X1) := superpose eq129 eq57 -- superposition 57,129
  have eq195 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) := superpose eq129 eq7 -- superposition 7,129
  have eq200 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X3)) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) = X3 := superpose eq129 eq7 -- superposition 7,129
  have eq209 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq129 eq6 -- superposition 6,129
  have eq388 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq129 eq188 -- superposition 188,129
  have eq441 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq188 eq209 -- superposition 209,188
  have eq444 (X0 X1 X2 : G) : (X1 ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) = X1 := superpose eq188 eq54 -- superposition 54,188
  have eq450 (X1 X2 : G) : (X1 ◇ (X2 ◇ X2)) = X1 := superpose eq200 eq444 -- forward demodulation 444,200
  have eq603 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ X1)) = (X3 ◇ (X2 ◇ X2)) := superpose eq450 eq57 -- superposition 57,450
  have eq608 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ X1)) = X3 := superpose eq450 eq603 -- forward demodulation 603,450
  have eq647 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3)) = X3 := superpose eq195 eq608 -- forward demodulation 608,195
  have eq667 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) = X3 := superpose eq388 eq647 -- forward demodulation 647,388
  have eq1688 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X2) = (X0 ◇ (X2 ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq667 eq7 -- superposition 7,667
  have eq1755 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X2) = (X0 ◇ (X2 ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq195 eq1688 -- forward demodulation 1688,195
  have eq1788 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X2) = (X0 ◇ (X2 ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq388 eq1755 -- forward demodulation 1755,388
  have eq3038 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X3) ◇ (X0 ◇ X3)) := superpose eq195 eq7 -- superposition 7,195
  have eq3204 (X0 X1 X3 : G) : (X1 ◇ X0) = ((X1 ◇ X3) ◇ (X0 ◇ X3)) := superpose eq667 eq3038 -- forward demodulation 3038,667
  have eq3562 (X0 : G) : sK0 ≠ (sK1 ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq3204 eq441 -- superposition 441,3204
  have eq3651 : sK0 ≠ ((sK1 ◇ sK1) ◇ ((sK0 ◇ sK0) ◇ sK0)) := superpose eq1788 eq3562 -- forward demodulation 3562,1788
  subsumption eq3651 eq667

theorem Equation42323216_implies_Equation129428317 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation129428317 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation42323216_implies_Equation125133544
#print axioms HNAllLaws.Equation42323216_implies_Equation125133690
#print axioms HNAllLaws.Equation125134008_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation125134008
#print axioms HNAllLaws.Equation126410158_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation126410158
#print axioms HNAllLaws.Equation42323216_implies_Equation126413906
#print axioms HNAllLaws.Equation126414357_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation126414357
#print axioms HNAllLaws.Equation42323216_implies_Equation129417142
#print axioms HNAllLaws.Equation129421079_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation129421079
#print axioms HNAllLaws.Equation129427940_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation129427940
#print axioms HNAllLaws.Equation129428317_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation129428317
