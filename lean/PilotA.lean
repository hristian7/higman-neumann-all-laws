import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation42302852_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation42302852 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X1) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X3) ◇ (((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X3))))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq17 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq6 eq8 -- superposition 8,6
  have eq64 (X0 X1 : G) : (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X1))) = X0 := superpose eq17 eq8 -- superposition 8,17
  have eq197 (X0 X1 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq17 eq64 -- superposition 64,17
  have eq225 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq17 eq197 -- forward demodulation 197,17
  have eq418 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq17 eq225 -- superposition 225,17
  have eq459 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := superpose eq17 eq418 -- forward demodulation 418,17
  have eq704 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq459 eq7 -- superposition 7,459
  have eq705 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X2) ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ X3))) = X2 := superpose eq459 eq6 -- superposition 6,459
  subsumption eq704 eq705

theorem Equation42323216_implies_Equation42302852 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation42302852 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42303162_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation42303162 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (X0 ◇ (((X5 ◇ X5) ◇ X1) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X3) ◇ (((X4 ◇ X4) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X3))))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((X0 ◇ X0) ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ X1)) ◇ ((((X4 ◇ X4) ◇ X4) ◇ X5) ◇ (X0 ◇ X5))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X3) ◇ (((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ X1)) ◇ X3))) ◇ X0)) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq17 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq6 eq8 -- superposition 8,6
  have eq113 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3))) = X2 := superpose eq17 eq6 -- superposition 6,17
  have eq160 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X3)) = (X2 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X3))) ◇ ((((X4 ◇ X4) ◇ X4) ◇ X5) ◇ (((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ X2)) ◇ X5))) ◇ X4)) := superpose eq9 eq10 -- superposition 10,9
  have eq162 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ X0) = (X1 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ X1)) ◇ X3))) ◇ X2)) := superpose eq17 eq10 -- superposition 10,17
  have eq224 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ X0) = (X1 ◇ (((X0 ◇ X0) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ X1)) ◇ X3))) ◇ X2)) := superpose eq17 eq162 -- forward demodulation 162,17
  have eq226 (X0 X2 X3 X4 X5 X6 X7 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)) = (X2 ◇ ((((X0 ◇ X0) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3))) ◇ ((((X4 ◇ X4) ◇ X4) ◇ X5) ◇ (((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ X2)) ◇ X5))) ◇ X4)) := superpose eq17 eq160 -- forward demodulation 160,17
  have eq236 (X0 X2 X3 X4 X5 X6 X7 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)) = (X2 ◇ (((X0 ◇ X0) ◇ ((((X4 ◇ X4) ◇ X4) ◇ X5) ◇ (((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ X2)) ◇ X5))) ◇ X4)) := superpose eq113 eq226 -- forward demodulation 226,113
  have eq240 (X0 X3 : G) : (X0 ◇ X0) = (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)) := superpose eq224 eq236 -- forward demodulation 236,224
  have eq242 (X0 X3 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)) := superpose eq17 eq240 -- forward demodulation 240,17
  have eq244 (X0 X3 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)) := superpose eq17 eq242 -- forward demodulation 242,17
  have eq252 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := superpose eq10 eq244 -- superposition 244,10
  have eq530 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq252 eq7 -- superposition 7,252
  have eq531 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X2) ◇ X3) ◇ (((X4 ◇ X4) ◇ X1) ◇ X3))) = X2 := superpose eq252 eq6 -- superposition 6,252
  subsumption eq530 eq531

theorem Equation42323216_implies_Equation42303162 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation42303162 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation42302852_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation42302852
#print axioms HNAllLaws.Equation42303162_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation42303162
