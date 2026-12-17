import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation129428374_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation129428374 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X4) ◇ (X3 ◇ X4)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X3) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X4) ◇ (X3 ◇ X4)) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X0)) = ((X0 ◇ X5) ◇ (X4 ◇ X5)) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ X1) ◇ (X3 ◇ (X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ X4)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq24 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq9 eq6 -- superposition 6,9
  have eq50 (X0 X2 X3 X4 X5 X6 : G) : (X0 ◇ (X3 ◇ (X5 ◇ ((((X2 ◇ X2) ◇ X3) ◇ X4) ◇ (((X6 ◇ X6) ◇ X5) ◇ X0))))) = X4 := superpose eq11 eq6 -- superposition 6,11
  have eq63 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3) = (X2 ◇ X3) := superpose eq24 eq9 -- superposition 9,24
  have eq65 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X4) ◇ (X1 ◇ X4)) := superpose eq24 eq6 -- superposition 6,24
  have eq91 (X1 X3 : G) : (X1 ◇ X1) = (X3 ◇ X3) := superpose eq9 eq65 -- forward demodulation 65,9
  have eq113 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X5)) = ((X5 ◇ X6) ◇ (((X2 ◇ X2) ◇ (((X4 ◇ X4) ◇ (X3 ◇ X3)) ◇ X0)) ◇ X6)) := superpose eq11 eq10 -- superposition 10,11
  have eq129 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ (((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X7) ◇ X0)) ◇ X8))) = (X0 ◇ (X4 ◇ (X7 ◇ X8))) := superpose eq6 eq10 -- superposition 10,6
  have eq184 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X3) = ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X4)) := superpose eq10 eq24 -- superposition 24,10
  have eq203 (X0 X3 X4 : G) : (X4 ◇ X3) = ((X0 ◇ X0) ◇ (X3 ◇ X4)) := superpose eq63 eq184 -- forward demodulation 184,63
  have eq256 (X0 X1 X4 X5 X6 X7 X8 : G) : (X0 ◇ (X4 ◇ (X7 ◇ X8))) = ((X1 ◇ X1) ◇ (X4 ◇ (((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X7) ◇ X0)) ◇ X8))) := superpose eq63 eq129 -- forward demodulation 129,63
  have eq265 (X0 X1 X2 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X5)) = ((X5 ◇ X6) ◇ (((X2 ◇ X2) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X6)) := superpose eq24 eq113 -- forward demodulation 113,24
  have eq314 (X0 X4 X5 X6 X7 X8 : G) : (X0 ◇ (X4 ◇ (X7 ◇ X8))) = ((((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X7) ◇ X0)) ◇ X8) ◇ X4) := superpose eq203 eq256 -- forward demodulation 256,203
  have eq318 (X0 X1 X5 X6 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X5)) = ((X5 ◇ X6) ◇ (X0 ◇ X6)) := superpose eq63 eq265 -- forward demodulation 265,63
  have eq343 (X0 X4 X6 X7 X8 : G) : (X0 ◇ (X4 ◇ (X7 ◇ X8))) = (((X0 ◇ ((X6 ◇ X6) ◇ X7)) ◇ X8) ◇ X4) := superpose eq203 eq314 -- forward demodulation 314,203
  have eq345 (X0 X5 X6 : G) : (X5 ◇ X0) = ((X5 ◇ X6) ◇ (X0 ◇ X6)) := superpose eq203 eq318 -- forward demodulation 318,203
  have eq435 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq91 eq7 -- superposition 7,91
  have eq457 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq345 eq435 -- forward demodulation 435,345
  have eq1054 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0))) ◇ sK0) ◇ ((X0 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0))) ◇ sK1))) := superpose eq9 eq457 -- superposition 457,9
  have eq1064 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ (((X0 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0))) ◇ sK1) ◇ (((X2 ◇ X2) ◇ X0) ◇ sK0)))) := superpose eq343 eq1054 -- forward demodulation 1054,343
  have eq1067 (X0 X2 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ (X0 ◇ ((((X2 ◇ X2) ◇ X0) ◇ sK0) ◇ (((X2 ◇ X2) ◇ X0) ◇ sK1))))) := superpose eq343 eq1064 -- forward demodulation 1064,343
  subsumption eq1067 eq50

theorem Equation42323216_implies_Equation129428374 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation129428374 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation147976245_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation147976245 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)))) ◇ X2) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X2 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ (((X1 ◇ X1) ◇ X1) ◇ X3))))) = (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X3) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)))) ◇ (((((X3 ◇ X3) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ ((X3 ◇ X3) ◇ X3)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2))) = ((X3 ◇ X3) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ X1) ◇ X1))) ◇ X2))) := superpose eq8 eq8 -- superposition 8,8
  have eq11 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X2)) := superpose eq8 eq8 -- superposition 8,8
  have eq12 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ X2) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq13 (X0 X1 X2 X3 : G) : (((X3 ◇ X3) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) = (((X3 ◇ X3) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ X2))) ◇ (X1 ◇ (((((X3 ◇ X3) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) ◇ ((X3 ◇ X3) ◇ X3)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)))) := superpose eq8 eq6 -- superposition 6,8
  have eq19 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (((X3 ◇ X3) ◇ X3) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2))) = (((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ X2) ◇ X4) ◇ (((X3 ◇ X3) ◇ X3) ◇ X4)) := superpose eq8 eq12 -- superposition 12,8
  have eq20 (X0 X1 : G) : (X0 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)))) = X1 := superpose eq12 eq12 -- superposition 12,12
  have eq22 (X0 X1 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0))) ◇ X0) = X1 := superpose eq12 eq12 -- superposition 12,12
  have eq23 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X0))) := superpose eq12 eq8 -- superposition 8,12
  have eq25 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0))) = X1 := superpose eq12 eq6 -- superposition 6,12
  have eq37 (X0 X1 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) = (((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) := superpose eq20 eq6 -- superposition 6,20
  have eq51 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) = (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2)))) ◇ X2) := superpose eq11 eq6 -- superposition 6,11
  have eq53 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ X2) = ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2))) ◇ X3) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X3)) := superpose eq11 eq12 -- superposition 12,11
  have eq54 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X1) ◇ X2) = (((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ X2) := superpose eq12 eq53 -- forward demodulation 53,12
  have eq56 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) := superpose eq6 eq51 -- forward demodulation 51,6
  have eq68 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = ((X1 ◇ X1) ◇ (X1 ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))))) := superpose eq56 eq56 -- superposition 56,56
  have eq87 (X0 X1 X2 : G) : (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) = (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X2) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X2)) := superpose eq56 eq12 -- superposition 12,56
  have eq88 (X0 X1 : G) : (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) = X0 := superpose eq12 eq87 -- forward demodulation 87,12
  have eq157 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X2)) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3))) = ((X1 ◇ X1) ◇ (X1 ◇ (X2 ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X0) ◇ X0))))) := superpose eq88 eq8 -- superposition 8,88
  have eq162 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (((X0 ◇ X0) ◇ X0) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)))) = X1 := superpose eq88 eq12 -- superposition 12,88
  have eq171 (X0 X1 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) = (X0 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq88 eq20 -- superposition 20,88
  have eq196 (X0 X1 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) := superpose eq12 eq171 -- forward demodulation 171,12
  have eq205 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X0)) = X1 := superpose eq88 eq162 -- forward demodulation 162,88
  have eq210 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X2)) = ((X1 ◇ X1) ◇ (X1 ◇ (X2 ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X0) ◇ X0))))) := superpose eq88 eq157 -- forward demodulation 157,88
  have eq380 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq196 eq196 -- superposition 196,196
  have eq386 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (X2 ◇ (((X1 ◇ X1) ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))))) = (((X3 ◇ X3) ◇ (X3 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X3)) := superpose eq196 eq8 -- superposition 8,196
  have eq397 (X0 X1 X2 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X2) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) = X1 := superpose eq196 eq12 -- superposition 12,196
  have eq428 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq196 eq88 -- superposition 88,196
  have eq430 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ X0))) := superpose eq196 eq56 -- superposition 56,196
  have eq445 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)))) = X2 := superpose eq196 eq20 -- superposition 20,196
  have eq456 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)))) = X2 := superpose eq23 eq445 -- forward demodulation 445,23
  have eq489 (X0 X1 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0)))) = X1 := superpose eq19 eq397 -- forward demodulation 397,19
  have eq500 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (X2 ◇ (((X1 ◇ X1) ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))))) = X2 := superpose eq205 eq386 -- forward demodulation 386,205
  have eq518 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)))) = X2 := superpose eq428 eq456 -- forward demodulation 456,428
  have eq540 (X0 X1 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X0) ◇ X0))) = X1 := superpose eq428 eq489 -- forward demodulation 489,428
  have eq548 (X0 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)) = X2 := superpose eq210 eq500 -- forward demodulation 500,210
  have eq556 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)))) = X2 := superpose eq428 eq518 -- forward demodulation 518,428
  have eq572 (X0 X2 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X2)) = X2 := superpose eq428 eq548 -- forward demodulation 548,428
  have eq576 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)))) = X2 := superpose eq428 eq556 -- forward demodulation 556,428
  have eq589 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq572 eq576 -- forward demodulation 576,572
  have eq593 (X0 X1 X2 X3 : G) : (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) = ((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))))) ◇ X3))) := superpose eq56 eq10 -- superposition 10,56
  have eq598 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1))))) ◇ X3))) = ((((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1))) ◇ X0) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq12 eq10 -- superposition 10,12
  have eq611 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)))) ◇ (((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ X3))) = ((X2 ◇ X2) ◇ (X2 ◇ (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ ((X1 ◇ X1) ◇ X1))) ◇ X3))) := superpose eq56 eq10 -- superposition 10,56
  have eq627 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) = (((((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ X1))) ◇ X2)))) ◇ X2) := superpose eq10 eq6 -- superposition 6,10
  have eq628 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ X3) = ((((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ X1))) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))))) := superpose eq10 eq8 -- superposition 8,10
  have eq633 (X0 X1 X2 X3 : G) : (X0 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ X1))) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) = (((X2 ◇ X2) ◇ (X2 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ X3) := superpose eq589 eq628 -- forward demodulation 628,589
  have eq634 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) = ((X0 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ X1))) ◇ X2)) ◇ X2) := superpose eq589 eq627 -- forward demodulation 627,589
  have eq648 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)))) ◇ (((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ X3))) = ((X2 ◇ X2) ◇ (X2 ◇ (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ X1) ◇ X3))) := superpose eq589 eq611 -- forward demodulation 611,589
  have eq661 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1))))) ◇ X3))) = ((((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1))) ◇ X0) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq589 eq598 -- forward demodulation 598,589
  have eq666 (X0 X1 X2 X3 : G) : (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) = ((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq68 eq593 -- forward demodulation 593,68
  have eq669 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X0)) ◇ X3) = (X0 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ X1))) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq589 eq633 -- forward demodulation 633,589
  have eq670 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) = ((X0 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ X2)) ◇ X2) := superpose eq205 eq634 -- forward demodulation 634,205
  have eq682 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)))) ◇ (((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ (((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ X3))) = ((X2 ◇ X2) ◇ (X2 ◇ (((X0 ◇ X0) ◇ X1) ◇ X3))) := superpose eq589 eq648 -- forward demodulation 648,589
  have eq694 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ ((X0 ◇ X0) ◇ X0))) ◇ X3))) = (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq205 eq661 -- forward demodulation 661,205
  have eq699 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) = (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)))) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq589 eq666 -- forward demodulation 666,589
  have eq702 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X0)) ◇ X3) = (X0 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq205 eq669 -- forward demodulation 669,205
  have eq703 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) = ((X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ X2)) ◇ X2) := superpose eq428 eq670 -- forward demodulation 670,428
  have eq714 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X2 ◇ (((X0 ◇ X0) ◇ X1) ◇ X3))) = (((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)))) ◇ (((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X0 ◇ X0) ◇ X3))) := superpose eq540 eq682 -- forward demodulation 682,540
  have eq729 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) = (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq428 eq699 -- forward demodulation 699,428
  have eq732 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X0)) ◇ X3) = (X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq428 eq702 -- forward demodulation 702,428
  have eq733 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) = ((X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ X2)) ◇ X2) := superpose eq37 eq703 -- forward demodulation 703,37
  have eq741 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X2 ◇ (((X0 ◇ X0) ◇ X1) ◇ X3))) = (((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)))) ◇ (X2 ◇ ((X0 ◇ X0) ◇ X3))) := superpose eq589 eq714 -- forward demodulation 714,589
  have eq755 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) = ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq428 eq729 -- forward demodulation 729,428
  have eq757 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X0)) ◇ X3) = (X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq37 eq732 -- forward demodulation 732,37
  have eq758 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) = ((X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ X2) := superpose eq428 eq733 -- forward demodulation 733,428
  have eq764 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X2 ◇ (((X0 ◇ X0) ◇ X1) ◇ X3))) = (((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ X3))) := superpose eq430 eq741 -- forward demodulation 741,430
  have eq773 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) = ((X0 ◇ X0) ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq589 eq755 -- forward demodulation 755,589
  have eq774 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X0)) ◇ X3) = (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq428 eq757 -- forward demodulation 757,428
  have eq775 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) = ((X0 ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2) := superpose eq428 eq758 -- forward demodulation 758,428
  have eq785 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X0)) ◇ X3) = (X0 ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq428 eq774 -- forward demodulation 774,428
  have eq786 (X0 X1 X2 : G) : ((X0 ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2) = X0 := superpose eq589 eq775 -- forward demodulation 775,589
  have eq863 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) = (((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X3)) ◇ ((X2 ◇ X2) ◇ X2)))) ◇ (X3 ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (X0 ◇ X0)))) := superpose eq380 eq13 -- superposition 13,380
  have eq886 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq380 eq7 -- superposition 7,380
  have eq951 (X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) = (((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X3)) ◇ ((X2 ◇ X2) ◇ X2)))) ◇ (X3 ◇ ((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)))) := superpose eq428 eq863 -- forward demodulation 863,428
  have eq1016 (X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) = (((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X3)) ◇ ((X2 ◇ X2) ◇ X2)))) ◇ (X3 ◇ X1)) := superpose eq589 eq951 -- forward demodulation 951,589
  have eq1048 (X1 X3 : G) : (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) = (((X1 ◇ X1) ◇ (X1 ◇ X3)) ◇ (X3 ◇ X1)) := superpose eq205 eq1016 -- forward demodulation 1016,205
  have eq1104 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X3)) ◇ X2) = ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2))) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)))))) := superpose eq786 eq8 -- superposition 8,786
  have eq1127 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X3)) ◇ X2) = ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2))) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ X3)) := superpose eq428 eq1104 -- forward demodulation 1104,428
  have eq1165 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X3)) ◇ X2) = ((((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)))) ◇ X2) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ X3)) := superpose eq785 eq1127 -- forward demodulation 1127,785
  have eq1182 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X3)) ◇ X2) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ X3)) := superpose eq6 eq1165 -- forward demodulation 1165,6
  have eq1215 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X3) = (X2 ◇ ((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ X1) ◇ X3))) := superpose eq380 eq785 -- superposition 785,380
  have eq1219 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X3)) ◇ X4) = (X3 ◇ ((X5 ◇ X5) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2))))) ◇ X2) ◇ X4))) := superpose eq785 eq785 -- superposition 785,785
  have eq1229 (X0 X1 X2 X3 : G) : (X3 ◇ ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ X2)))) = (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X3)) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) := superpose eq10 eq785 -- superposition 785,10
  have eq1231 (X0 X1 X2 : G) : (X2 ◇ X0) = (((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0))) := superpose eq12 eq785 -- superposition 785,12
  have eq1233 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) = (X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq56 eq785 -- superposition 785,56
  have eq1290 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X3)) ◇ X4) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2))))) ◇ X2) ◇ X4)) = X3 := superpose eq785 eq12 -- superposition 12,785
  have eq1367 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X3)) ◇ X4) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ X4)) = X3 := superpose eq430 eq1290 -- forward demodulation 1290,430
  have eq1422 (X0 X1 X2 : G) : (X1 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) := superpose eq589 eq1233 -- forward demodulation 1233,589
  have eq1425 (X0 X1 X2 X3 : G) : (X3 ◇ ((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)))) = (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X3)) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) := superpose eq694 eq1229 -- forward demodulation 1229,694
  have eq1435 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X3)) ◇ X4) = (X3 ◇ ((X5 ◇ X5) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ X4))) := superpose eq430 eq1219 -- forward demodulation 1219,430
  have eq1467 (X0 X1 X2 X3 X4 : G) : ((((((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)))) ◇ X2) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X3)) ◇ X4) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ X4)) = X3 := superpose eq785 eq1367 -- forward demodulation 1367,785
  have eq1505 (X0 X1 : G) : (X1 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X1)) := superpose eq88 eq1422 -- forward demodulation 1422,88
  have eq1507 (X0 X1 X2 X3 : G) : (X3 ◇ ((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)))) = (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X3)) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) := superpose eq1048 eq1425 -- forward demodulation 1425,1048
  have eq1516 (X0 X1 X2 X3 X4 X5 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)))) ◇ X2) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X3)) ◇ X4) = (X3 ◇ ((X5 ◇ X5) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ X4))) := superpose eq785 eq1435 -- forward demodulation 1435,785
  have eq1539 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X3)) ◇ X4) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ X4)) = X3 := superpose eq6 eq1467 -- forward demodulation 1467,6
  have eq1563 (X0 X1 X2 X3 : G) : (X3 ◇ ((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)))) = ((X3 ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) := superpose eq1505 eq1507 -- forward demodulation 1507,1505
  have eq1565 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ ((X5 ◇ X5) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ X4))) = (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X3)) ◇ X4) := superpose eq6 eq1516 -- forward demodulation 1516,6
  have eq1585 (X0 X2 X3 X4 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X3)) ◇ X2) ◇ X4) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ X4)) = X3 := superpose eq1182 eq1539 -- forward demodulation 1539,1182
  have eq1603 (X0 X1 X2 X3 : G) : ((X3 ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) = (X3 ◇ ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)))) := superpose eq773 eq1563 -- forward demodulation 1563,773
  have eq1605 (X0 X2 X3 X4 X5 : G) : (X3 ◇ ((X5 ◇ X5) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ X4))) = ((((X0 ◇ X0) ◇ (X0 ◇ X3)) ◇ X2) ◇ X4) := superpose eq1182 eq1565 -- forward demodulation 1565,1182
  have eq1622 (X0 X2 X3 X4 : G) : ((((X3 ◇ X0) ◇ X2) ◇ X4) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ X4)) = X3 := superpose eq1505 eq1585 -- forward demodulation 1585,1505
  have eq1633 (X0 X1 X2 X3 : G) : ((X3 ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) = (X3 ◇ ((((X1 ◇ X1) ◇ X1) ◇ X2) ◇ X0)) := superpose eq1505 eq1603 -- forward demodulation 1603,1505
  have eq1635 (X0 X2 X3 X4 X5 : G) : (X3 ◇ ((X5 ◇ X5) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ X4))) = (((X3 ◇ X0) ◇ X2) ◇ X4) := superpose eq1505 eq1605 -- forward demodulation 1605,1505
  have eq1723 (X0 X1 X2 : G) : (X0 ◇ X2) = ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0)) ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)))) := superpose eq22 eq786 -- superposition 786,22
  have eq1730 (X0 X1 X2 : G) : (X0 ◇ X2) = ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2)))) := superpose eq764 eq1723 -- forward demodulation 1723,764
  have eq1777 (X0 X1 X2 : G) : (X0 ◇ X2) = (((X1 ◇ X1) ◇ (X2 ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0)))) ◇ (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2)) := superpose eq1215 eq1730 -- forward demodulation 1730,1215
  have eq1817 (X0 X1 X2 : G) : (X0 ◇ X2) = (((X1 ◇ X1) ◇ (X2 ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0)))) ◇ (X1 ◇ X1)) := superpose eq786 eq1777 -- forward demodulation 1777,786
  have eq1847 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0)))) := superpose eq428 eq1817 -- forward demodulation 1817,428
  have eq1872 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))))) := superpose eq1505 eq1847 -- forward demodulation 1847,1505
  have eq1892 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq428 eq1872 -- forward demodulation 1872,428
  have eq1996 (X0 X1 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0)))) ◇ X0) = (((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0)))) := superpose eq12 eq23 -- superposition 23,12
  have eq2016 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ X2))) = ((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2))) := superpose eq23 eq10 -- superposition 10,23
  have eq2038 (X0 X1 X2 X3 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) = ((X1 ◇ X1) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ X3))) := superpose eq23 eq10 -- superposition 10,23
  have eq2091 (X0 X1 X2 X3 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) = ((((X2 ◇ X2) ◇ (X2 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ X3) ◇ X1) := superpose eq1505 eq2038 -- forward demodulation 2038,1505
  have eq2113 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ X2))) = ((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X1 ◇ X1) ◇ X1) ◇ X2) ◇ X0))) := superpose eq1633 eq2016 -- forward demodulation 2016,1633
  have eq2129 (X0 X1 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0)))) ◇ X0) = ((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1))) := superpose eq428 eq1996 -- forward demodulation 1996,428
  have eq2176 (X0 X1 X2 X3 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) = (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2) ◇ X3) ◇ X1) := superpose eq1505 eq2091 -- forward demodulation 2091,1505
  have eq2193 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ X2))) = ((((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ X1) ◇ X2) ◇ X0) := superpose eq1635 eq2113 -- forward demodulation 2113,1635
  have eq2202 (X0 X1 : G) : (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0))) = (((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0)))) ◇ X0) := superpose eq1505 eq2129 -- forward demodulation 2129,1505
  have eq2246 (X0 X1 X2 X3 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) = ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X2) ◇ X3) ◇ X1) := superpose eq428 eq2176 -- forward demodulation 2176,428
  have eq2259 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ X2))) = ((((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0))) ◇ X1) ◇ X2) ◇ X0) := superpose eq1048 eq2193 -- forward demodulation 2193,1048
  have eq2266 (X0 X1 : G) : (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0))) = ((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0))) ◇ X0) := superpose eq1505 eq2202 -- forward demodulation 2202,1505
  have eq2303 (X0 X1 X2 X3 : G) : (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)))) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) = ((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X2) ◇ X3) ◇ X1) := superpose eq1048 eq2246 -- forward demodulation 2246,1048
  have eq2313 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ X0))) ◇ X2))) = ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ X0) := superpose eq1622 eq2259 -- forward demodulation 2259,1622
  have eq2320 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X0))) := superpose eq1231 eq2266 -- forward demodulation 2266,1231
  have eq2351 (X0 X1 X2 X3 : G) : ((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X2) ◇ X3) ◇ X1) = (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)))) ◇ ((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ X1))) := superpose eq1633 eq2303 -- forward demodulation 2303,1633
  have eq2358 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ X0) = ((((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ X0))) ◇ X2) ◇ X0) := superpose eq1505 eq2313 -- forward demodulation 2313,1505
  have eq2364 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ X1)) := superpose eq1505 eq2320 -- forward demodulation 2320,1505
  have eq2382 (X0 X1 X2 X3 : G) : ((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X2) ◇ X3) ◇ X1) = (((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)))) ◇ X2) ◇ X3) ◇ X1) := superpose eq1635 eq2351 -- forward demodulation 2351,1635
  have eq2388 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ X1) ◇ X2) ◇ X0) = ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ X0) := superpose eq430 eq2358 -- forward demodulation 2358,430
  have eq2408 (X0 X1 X2 X3 : G) : ((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X2) ◇ X3) ◇ X1) = ((((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X2) ◇ X3) ◇ X1) := superpose eq589 eq2382 -- forward demodulation 2382,589
  have eq2469 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X1)) ◇ X3))) = (((((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ ((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))))) ◇ (((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ ((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))))) := superpose eq13 eq25 -- superposition 25,13
  have eq2517 (X0 X1 : G) : ((X1 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0))) = X1 := superpose eq25 eq786 -- superposition 786,25
  have eq2531 (X0 X1 : G) : ((X1 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X1 := superpose eq2364 eq2517 -- forward demodulation 2517,2364
  have eq2570 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X1)) ◇ X3))) = (((((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ ((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))))) ◇ (((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ (((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))))) := superpose eq2364 eq2469 -- forward demodulation 2469,2364
  have eq2615 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X1)) ◇ X3))) = (((((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ ((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))))) ◇ (((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))))) := superpose eq773 eq2570 -- forward demodulation 2570,773
  have eq2654 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X1)) ◇ X3))) = (((((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ ((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))))) ◇ (((X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)) ◇ X1)) := superpose eq1505 eq2615 -- forward demodulation 2615,1505
  have eq2687 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X1)) ◇ X3))) = (((((X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ X0))) ◇ (X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ X0)))) ◇ ((X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ X0))) ◇ (X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ X0))))) ◇ (((X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ X0))) ◇ (X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ X0)))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X2 ◇ X2) ◇ X2) ◇ X3) ◇ X0)) ◇ X1)) := superpose eq1633 eq2654 -- forward demodulation 2654,1633
  have eq2716 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X1)) ◇ X3))) = (((((X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ ((X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))))) ◇ (((X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)) ◇ X1)) := superpose eq1892 eq2687 -- forward demodulation 2687,1892
  have eq2737 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X1)) ◇ X3))) = (((((X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ ((X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))))) ◇ ((X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))))) ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)) ◇ X1)) := superpose eq430 eq2716 -- forward demodulation 2716,430
  have eq2751 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X1)) ◇ X3))) = (((((X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ (((X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))))) ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)) ◇ X1)) := superpose eq1048 eq2737 -- forward demodulation 2737,1048
  have eq2759 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X1)) ◇ X3))) = (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq1892 eq2751 -- forward demodulation 2751,1892
  have eq2764 (X0 X1 X2 X3 : G) : ((((X2 ◇ X2) ◇ (X2 ◇ X1)) ◇ X3) ◇ X0) = (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq1505 eq2759 -- forward demodulation 2759,1505
  have eq2768 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X3) ◇ X0) = (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) := superpose eq1505 eq2764 -- forward demodulation 2764,1505
  have eq3196 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ sK1) ◇ sK2))) := superpose eq54 eq886 -- superposition 886,54
  have eq3226 (X0 X1 X2 X3 X4 : G) : (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X2)) ◇ X3) = (X2 ◇ ((X4 ◇ X4) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))))) ◇ X3))) := superpose eq54 eq785 -- superposition 785,54
  have eq3277 (X0 X1 X2 X3 : G) : (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) ◇ X2)) ◇ X3) = (X2 ◇ (X3 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))))))) := superpose eq1892 eq3226 -- forward demodulation 3226,1892
  have eq3307 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ ((((((sK2 ◇ sK2) ◇ sK2) ◇ ((sK2 ◇ sK2) ◇ sK2)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ sK1) ◇ sK2))) := superpose eq2408 eq3196 -- forward demodulation 3196,2408
  have eq3420 (X0 X2 X3 : G) : (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X3) = (X2 ◇ (X3 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)))) := superpose eq56 eq3277 -- forward demodulation 3277,56
  have eq3442 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ sK1) ◇ sK2))) := superpose eq1892 eq3307 -- forward demodulation 3307,1892
  have eq3529 (X0 X2 X3 : G) : (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X3) = (X2 ◇ (X3 ◇ X0)) := superpose eq589 eq3420 -- forward demodulation 3420,589
  have eq3543 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((((sK1 ◇ sK1) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ sK1) ◇ sK2))) := superpose eq2388 eq3442 -- forward demodulation 3442,2388
  have eq3612 (X0 X2 X3 : G) : (X2 ◇ (X3 ◇ X0)) = ((X2 ◇ ((X0 ◇ X0) ◇ X0)) ◇ X3) := superpose eq1505 eq3529 -- forward demodulation 3529,1505
  have eq3623 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq2531 eq3543 -- forward demodulation 3543,2531
  have eq3686 (X0 : G) : sK0 ≠ (((sK1 ◇ sK1) ◇ sK2) ◇ (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2)) := superpose eq2768 eq3623 -- forward demodulation 3623,2768
  have eq3737 (X0 : G) : sK0 ≠ (((sK1 ◇ sK1) ◇ sK2) ◇ ((((sK2 ◇ sK2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2)) := superpose eq2388 eq3686 -- forward demodulation 3686,2388
  have eq3779 (X0 : G) : sK0 ≠ (((sK1 ◇ sK1) ◇ sK2) ◇ (((sK2 ◇ sK2) ◇ (sK0 ◇ (X0 ◇ X0))) ◇ sK2)) := superpose eq3612 eq3737 -- forward demodulation 3737,3612
  have eq3814 (X0 : G) : sK0 ≠ (((sK1 ◇ sK1) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK0) ◇ sK2)) := superpose eq1892 eq3779 -- forward demodulation 3779,1892
  have eq3876 (X0 X1 : G) : sK0 ≠ (((X0 ◇ X0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK0) ◇ sK2)) := superpose eq380 eq3814 -- superposition 3814,380
  have eq4919 : sK0 ≠ sK0 := superpose eq12 eq3876 -- superposition 3876,12
  subsumption eq4919 rfl

theorem Equation42323216_implies_Equation147976245 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation147976245 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation147976527 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation147976527 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation147979351_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation147979351 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq7 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X0 ◇ X0) ◇ X2) ◇ X3)))) ◇ X3) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ (((X0 ◇ X0) ◇ X2) ◇ X3))) ◇ (X4 ◇ X0))) ◇ X3) = X4 := superpose eq7 eq7 -- superposition 7,7
  have eq11 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X5 ◇ X5) ◇ (X6 ◇ (X0 ◇ (((X0 ◇ X0) ◇ X6) ◇ X3)))) = (((X1 ◇ X1) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ X4))) ◇ X0)) ◇ X4) := superpose eq7 eq8 -- superposition 8,7
  have eq12 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ X4))) ◇ X0)) ◇ X4) = ((X5 ◇ X5) ◇ ((X6 ◇ (X7 ◇ (((X7 ◇ X7) ◇ X6) ◇ X3))) ◇ (X0 ◇ X7))) := superpose eq8 eq8 -- superposition 8,8
  have eq13 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ X0) ◇ (X3 ◇ X0))) = X3 := superpose eq7 eq8 -- superposition 8,7
  have eq14 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ X4))) ◇ (X0 ◇ X3)) ◇ (X5 ◇ X0))) ◇ X4) = X5 := superpose eq8 eq7 -- superposition 7,8
  have eq21 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X4 ◇ X3))) ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ X0) ◇ (X3 ◇ X0))) = X4 := superpose eq7 eq14 -- superposition 14,7
  have eq22 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X6 ◇ X6) ◇ (X7 ◇ (X0 ◇ (((X0 ◇ X0) ◇ X7) ◇ X5)))) = (((X1 ◇ X1) ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ X4))) ◇ (X5 ◇ X3)) ◇ X0)) ◇ X4) := superpose eq7 eq14 -- superposition 14,7
  have eq87 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ (((X2 ◇ X2) ◇ X1) ◇ X3))) ◇ X4)) ◇ X3) ◇ X2) = X4 := superpose eq11 eq7 -- superposition 7,11
  have eq110 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X3) ◇ ((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X1) ◇ X3)))) = X2 := superpose eq11 eq8 -- superposition 8,11
  have eq302 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ (((X2 ◇ X2) ◇ X1) ◇ X3))) ◇ (X4 ◇ X2))) = ((X5 ◇ X5) ◇ (X6 ◇ (X4 ◇ (((X4 ◇ X4) ◇ X6) ◇ X3)))) := superpose eq12 eq11 -- superposition 11,12
  have eq382 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X0 ◇ X0) ◇ X2) ◇ (X4 ◇ ((X0 ◇ X5) ◇ ((((X0 ◇ X5) ◇ (X0 ◇ X5)) ◇ X4) ◇ X5))))))) := superpose eq110 eq110 -- superposition 110,110
  have eq417 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X2) = (X1 ◇ (X2 ◇ (((X2 ◇ X2) ◇ X1) ◇ (X3 ◇ ((X0 ◇ X4) ◇ ((((X0 ◇ X4) ◇ (X0 ◇ X4)) ◇ X3) ◇ X4)))))) := superpose eq110 eq87 -- superposition 87,110
  have eq462 (X0 X1 X3 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq417 eq382 -- forward demodulation 382,417
  have eq464 (X0 X1 X3 X4 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X1)) = ((X3 ◇ X3) ◇ (X4 ◇ X4)) := superpose eq462 eq462 -- superposition 462,462
  have eq468 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq462 eq462 -- superposition 462,462
  have eq472 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq462 eq462 -- superposition 462,462
  have eq1100 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1))) = X2 := superpose eq472 eq13 -- superposition 13,472
  have eq1123 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq472 eq6 -- superposition 6,472
  have eq2443 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ sK1) ◇ sK2))) := superpose eq468 eq1123 -- superposition 1123,468
  have eq2482 (X0 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ X2) ◇ (X4 ◇ X2))) = X4 := superpose eq468 eq13 -- superposition 13,468
  have eq3292 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X4 ◇ (X3 ◇ X3)))) = X4 := superpose eq464 eq1100 -- superposition 1100,464
  have eq3293 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X3 ◇ (X2 ◇ X2)))) = X3 := superpose eq462 eq1100 -- superposition 1100,462
  have eq3977 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ ((((((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ X2) ◇ (X4 ◇ X2)) ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ X2) ◇ (X4 ◇ X2))) ◇ (X5 ◇ X5)) ◇ (X6 ◇ ((X7 ◇ X7) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ (X0 ◇ X4)))))) ◇ ((((((((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ X2) ◇ (X4 ◇ X2)) ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ X2) ◇ (X4 ◇ X2))) ◇ (X5 ◇ X5)) ◇ (((((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ X2) ◇ (X4 ◇ X2)) ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ X2) ◇ (X4 ◇ X2))) ◇ (X5 ◇ X5))) ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ X2) ◇ (X4 ◇ X2))) ◇ X0)) = X6 := superpose eq21 eq21 -- superposition 21,21
  have eq4004 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ (X4 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3)))))) ◇ (X0 ◇ X0)) = X4 := superpose eq472 eq21 -- superposition 21,472
  have eq4060 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ (X0 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5)))))) := superpose eq21 eq3293 -- superposition 3293,21
  have eq4084 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq3292 eq4060 -- forward demodulation 4060,3292
  have eq4095 (X0 X4 : G) : (X4 ◇ (X0 ◇ X0)) = X4 := superpose eq3292 eq4004 -- forward demodulation 4004,3292
  have eq4113 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ ((((((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ X2) ◇ (X4 ◇ X2)) ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ X2) ◇ (X4 ◇ X2))) ◇ (X5 ◇ X5)) ◇ (X6 ◇ ((X7 ◇ X7) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ (X0 ◇ X4)))))) ◇ (X4 ◇ X0)) = X6 := superpose eq2482 eq3977 -- forward demodulation 3977,2482
  have eq4161 (X0 X1 X2 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (((((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X2) ◇ (X4 ◇ X2)) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X2) ◇ (X4 ◇ X2))) ◇ (X5 ◇ X5)) ◇ (X6 ◇ ((X7 ◇ X7) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X4)))))) ◇ (X4 ◇ X0)) = X6 := superpose eq4095 eq4113 -- forward demodulation 4113,4095
  have eq4183 (X0 X1 X2 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ (((((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X2) ◇ (X4 ◇ X2)) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X2) ◇ (X4 ◇ X2))) ◇ (X5 ◇ X5)) ◇ (X6 ◇ (X0 ◇ X4)))) ◇ (X4 ◇ X0)) = X6 := superpose eq4084 eq4161 -- forward demodulation 4161,4084
  have eq4194 (X0 X1 X2 X4 X6 : G) : (((X1 ◇ X1) ◇ ((((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X2) ◇ (X4 ◇ X2)) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X2) ◇ (X4 ◇ X2))) ◇ (X6 ◇ (X0 ◇ X4)))) ◇ (X4 ◇ X0)) = X6 := superpose eq4095 eq4183 -- forward demodulation 4183,4095
  have eq4196 (X0 X4 X6 : G) : ((X6 ◇ (X0 ◇ X4)) ◇ (X4 ◇ X0)) = X6 := superpose eq4084 eq4194 -- forward demodulation 4194,4084
  have eq4694 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ (X5 ◇ X5))))) ◇ (X6 ◇ X3)) ◇ (((((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ (X5 ◇ X5))))) ◇ (X6 ◇ X3)) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ (X5 ◇ X5))))) ◇ (X6 ◇ X3))) ◇ X1) ◇ X6))))) = X4 := superpose eq22 eq3293 -- superposition 3293,22
  have eq4747 (X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ (X5 ◇ X5))))) ◇ (X6 ◇ X3)) ◇ (((((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ (X5 ◇ X5))))) ◇ (X6 ◇ X3)) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ (X5 ◇ X5))))) ◇ (X6 ◇ X3))) ◇ X1) ◇ X6))) = X4 := superpose eq4084 eq4694 -- forward demodulation 4694,4084
  have eq5041 (X1 X2 X3 X4 X6 : G) : (X1 ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ X4))) ◇ (X6 ◇ X3)) ◇ (((((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ X4))) ◇ (X6 ◇ X3)) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ X4))) ◇ (X6 ◇ X3))) ◇ X1) ◇ X6))) = X4 := superpose eq4095 eq4747 -- forward demodulation 4747,4095
  have eq5692 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X1)) := superpose eq472 eq4196 -- superposition 4196,472
  have eq5780 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ (X0 ◇ (X0 ◇ X0))) ◇ (X4 ◇ X0))) = ((X5 ◇ X5) ◇ (X6 ◇ (X4 ◇ (((X4 ◇ X4) ◇ X6) ◇ (X3 ◇ X2))))) := superpose eq4196 eq302 -- superposition 302,4196
  have eq5790 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (((X4 ◇ X4) ◇ X0) ◇ X5))))) = (((X6 ◇ X6) ◇ (X0 ◇ X3)) ◇ X5) := superpose eq4196 eq22 -- superposition 22,4196
  have eq5877 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (X3 ◇ X4)) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X0 ◇ X0) ◇ X2) ◇ (X4 ◇ X3))))) := superpose eq4196 eq110 -- superposition 110,4196
  have eq5896 (X0 X3 X4 X5 X6 : G) : (((X6 ◇ X6) ◇ (X0 ◇ X3)) ◇ X5) = (X3 ◇ (X5 ◇ ((X4 ◇ X4) ◇ X0))) := superpose eq5877 eq5790 -- forward demodulation 5790,5877
  have eq5900 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ (X0 ◇ (X0 ◇ X0))) ◇ (X4 ◇ X0))) = (X4 ◇ (X2 ◇ X3)) := superpose eq5877 eq5780 -- forward demodulation 5780,5877
  have eq6007 (X0 X3 X4 X5 : G) : (X3 ◇ (X5 ◇ ((X4 ◇ X4) ◇ X0))) = ((X3 ◇ X0) ◇ X5) := superpose eq5692 eq5896 -- forward demodulation 5896,5692
  have eq6009 (X0 X2 X3 X4 : G) : (X4 ◇ (X2 ◇ X3)) = ((X4 ◇ X0) ◇ ((X2 ◇ X3) ◇ (X0 ◇ (X0 ◇ X0)))) := superpose eq5692 eq5900 -- forward demodulation 5900,5692
  have eq6071 (X0 X2 X3 X4 : G) : (X4 ◇ (X2 ◇ X3)) = ((X4 ◇ X0) ◇ ((X2 ◇ X3) ◇ X0)) := superpose eq4095 eq6009 -- forward demodulation 6009,4095
  have eq6126 (X0 X1 X2 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ (((((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ (((((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3))) ◇ X1) ◇ X5))))) ◇ sK0) ◇ sK2) ◇ ((((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ (((((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3))) ◇ X1) ◇ X5))))) ◇ sK1) ◇ sK2))) := superpose eq22 eq2443 -- superposition 2443,22
  have eq6164 (X0 X1 X2 X3 X4 X5 X6 : G) : sK0 ≠ (sK1 ◇ ((((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ (((((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3))) ◇ X1) ◇ X5))))) ◇ sK0) ◇ (((X6 ◇ X6) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ (((((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3))) ◇ X1) ◇ X5))))) ◇ sK1))) := superpose eq6071 eq6126 -- forward demodulation 6126,6071
  have eq6180 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ (((((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3))) ◇ X1) ◇ X5))) ◇ (X0 ◇ X0)) ◇ sK0) ◇ (((X1 ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ (((((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3))) ◇ X1) ◇ X5))) ◇ (X0 ◇ X0)) ◇ sK1))) := superpose eq5692 eq6164 -- forward demodulation 6164,5692
  have eq6196 (X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ (((((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3))) ◇ X1) ◇ X5))) ◇ sK0) ◇ ((X1 ◇ (((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ (((((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3)) ◇ ((X2 ◇ (X3 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X4 ◇ X4)))) ◇ (X5 ◇ X3))) ◇ X1) ◇ X5))) ◇ sK1))) := superpose eq4095 eq6180 -- forward demodulation 6180,4095
  have eq6212 (X4 : G) : sK0 ≠ (sK1 ◇ (((X4 ◇ X4) ◇ sK0) ◇ ((X4 ◇ X4) ◇ sK1))) := superpose eq5041 eq6196 -- forward demodulation 6196,5041
  have eq6227 (X4 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X4 ◇ X4) ◇ sK0)) := superpose eq6007 eq6212 -- forward demodulation 6212,6007
  subsumption eq6227 eq4084

theorem Equation42323216_implies_Equation147979351 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation147979351 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation147979800_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation147979800 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)))) ◇ X3) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) ◇ (X4 ◇ X0))) ◇ X3) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X1 ◇ X1) ◇ X2) ◇ X5))))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ X5) := superpose eq6 eq6 -- superposition 6,6
  have eq14 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X5 ◇ X5) ◇ (X6 ◇ (X0 ◇ (((X5 ◇ X5) ◇ X6) ◇ X3)))) = (((X1 ◇ X1) ◇ ((X2 ◇ (X3 ◇ (((X1 ◇ X1) ◇ X2) ◇ X4))) ◇ X0)) ◇ X4) := superpose eq6 eq8 -- superposition 8,6
  have eq16 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ X2))) = X3 := superpose eq6 eq8 -- superposition 8,6
  have eq18 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X3 ◇ X3) ◇ ((X4 ◇ (X5 ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X1 ◇ X1) ◇ X2) ◇ X6)))) ◇ (X0 ◇ X5))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ X6) := superpose eq8 eq6 -- superposition 6,8
  have eq32 (X0 X1 X2 X3 X4 X5 : G) : (((X3 ◇ X3) ◇ (X5 ◇ X5)) ◇ (((X0 ◇ X0) ◇ X1) ◇ X4)) = ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3)))) ◇ X4)) := superpose eq9 eq9 -- superposition 9,9
  have eq35 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ X3)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq51 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ X3) ◇ (((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0))) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3)) := superpose eq35 eq35 -- superposition 35,35
  have eq54 (X0 X1 X2 : G) : (X0 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X2)))) = X2 := superpose eq35 eq35 -- superposition 35,35
  have eq119 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0)) := superpose eq35 eq54 -- superposition 54,35
  have eq154 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq51 eq119 -- forward demodulation 119,51
  have eq244 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1))) = X2 := superpose eq154 eq16 -- superposition 16,154
  have eq268 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ X0)))) := superpose eq154 eq54 -- superposition 54,154
  have eq272 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq35 eq268 -- forward demodulation 268,35
  have eq275 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1))) = X2 := superpose eq154 eq244 -- forward demodulation 244,154
  have eq462 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ ((X0 ◇ X0) ◇ (X3 ◇ (X2 ◇ X2)))) = X3 := superpose eq272 eq16 -- superposition 16,272
  have eq465 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq272 eq7 -- superposition 7,272
  have eq480 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X2) ◇ X3) = (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ X3) := superpose eq272 eq6 -- superposition 6,272
  have eq481 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) = (((X3 ◇ X3) ◇ (X4 ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X5)))) ◇ X5) := superpose eq272 eq9 -- superposition 9,272
  have eq492 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) := superpose eq6 eq481 -- forward demodulation 481,6
  have eq494 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X3 ◇ (X2 ◇ X2)))) = X3 := superpose eq480 eq462 -- forward demodulation 462,480
  have eq507 (X0 X1 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X3)) = X3 := superpose eq492 eq494 -- forward demodulation 494,492
  have eq513 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X3)) = X3 := superpose eq154 eq507 -- forward demodulation 507,154
  have eq598 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X5))))) = (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ (X5 ◇ X0)) := superpose eq54 eq14 -- superposition 14,54
  have eq713 (X0 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ X3)) ◇ X5) = (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ (X5 ◇ X0)) := superpose eq9 eq598 -- forward demodulation 598,9
  have eq768 (X0 X3 X4 X5 : G) : (X3 ◇ X5) = (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ (X5 ◇ X0)) := superpose eq513 eq713 -- forward demodulation 713,513
  have eq838 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (X2 ◇ X1))) := superpose eq154 eq18 -- superposition 18,154
  have eq972 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ (X2 ◇ X1))) := superpose eq480 eq838 -- forward demodulation 838,480
  have eq1017 (X0 X2 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X2 := superpose eq275 eq972 -- forward demodulation 972,275
  have eq1042 (X0 X2 : G) : (X2 ◇ (X0 ◇ X0)) = X2 := superpose eq768 eq1017 -- forward demodulation 1017,768
  have eq1098 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ X3)))) ◇ X3) = X2 := superpose eq1042 eq6 -- superposition 6,1042
  have eq1115 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X3)) ◇ X2) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X0) ◇ (X3 ◇ X0))) := superpose eq1042 eq18 -- superposition 18,1042
  have eq1116 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X0)) = (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0)) ◇ X2) := superpose eq1042 eq9 -- superposition 9,1042
  have eq1164 (X0 X1 X2 : G) : (X0 ◇ X2) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X0)) := superpose eq513 eq1116 -- forward demodulation 1116,513
  have eq1165 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X3)) ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ (X3 ◇ X0))) := superpose eq154 eq1115 -- forward demodulation 1115,154
  have eq1177 (X0 X2 X3 : G) : ((X2 ◇ ((X0 ◇ X0) ◇ X3)) ◇ X3) = X2 := superpose eq513 eq1098 -- forward demodulation 1098,513
  have eq1209 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ X2) := superpose eq154 eq1164 -- forward demodulation 1164,154
  have eq1210 (X0 X1 X2 X3 : G) : (X3 ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ (X3 ◇ X0))) := superpose eq513 eq1165 -- forward demodulation 1165,513
  have eq1233 (X0 X2 X3 : G) : (X3 ◇ X2) = ((X3 ◇ X0) ◇ (X2 ◇ X0)) := superpose eq1209 eq1210 -- forward demodulation 1210,1209
  have eq1459 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) ◇ (X2 ◇ X2))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) ◇ (X2 ◇ X2))) ◇ sK1) ◇ sK2))) := superpose eq32 eq465 -- superposition 465,32
  have eq1472 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X2 ◇ X2) ◇ ((X3 ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X0 ◇ X0))) ◇ X6)) ◇ X4) = ((X5 ◇ X5) ◇ ((X5 ◇ X5) ◇ (X6 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4))))) := superpose eq32 eq9 -- superposition 9,32
  have eq1587 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X2 ◇ X2) ◇ ((X3 ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X0 ◇ X0))) ◇ X6)) ◇ X4) = ((X6 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4))) ◇ (X5 ◇ X5)) := superpose eq1209 eq1472 -- forward demodulation 1472,1209
  have eq1600 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) ◇ (X2 ◇ X2))) ◇ sK0) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) ◇ (X2 ◇ X2))) ◇ sK1))) := superpose eq1233 eq1459 -- forward demodulation 1459,1233
  have eq1844 (X0 X1 X2 X3 X4 X5 X6 : G) : (X6 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4))) = (((X2 ◇ X2) ◇ ((X3 ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X0 ◇ X0))) ◇ X6)) ◇ X4) := superpose eq1042 eq1587 -- forward demodulation 1587,1042
  have eq1857 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) ◇ (X2 ◇ X2))) ◇ sK0) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))))) ◇ sK1))) := superpose eq480 eq1600 -- forward demodulation 1600,480
  have eq2098 (X0 X1 X2 X3 X4 X5 X6 : G) : (X6 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4))) = ((X6 ◇ (X3 ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X0 ◇ X0)))) ◇ X4) := superpose eq1209 eq1844 -- forward demodulation 1844,1209
  have eq2111 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) ◇ (X2 ◇ X2))) ◇ sK0) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ (X1 ◇ X1)) ◇ sK1))) := superpose eq1209 eq1857 -- forward demodulation 1857,1209
  have eq2344 (X0 X1 X2 X3 X4 X6 : G) : (X6 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4))) = ((X6 ◇ (X3 ◇ (X0 ◇ X0))) ◇ X4) := superpose eq1209 eq2098 -- forward demodulation 2098,1209
  have eq2357 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) ◇ (X2 ◇ X2))) ◇ sK0) ◇ ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) ◇ sK1))) := superpose eq480 eq2111 -- forward demodulation 2111,480
  have eq2558 (X0 X1 X2 X3 X4 X6 : G) : (X6 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4))) = ((X6 ◇ X3) ◇ X4) := superpose eq1042 eq2344 -- forward demodulation 2344,1042
  have eq2570 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) ◇ (X2 ◇ X2))) ◇ sK0) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ sK1))) := superpose eq1042 eq2357 -- forward demodulation 2357,1042
  have eq2718 (X1 X2 X3 X4 X6 : G) : (X6 ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4))) = ((X6 ◇ X3) ◇ X4) := superpose eq1209 eq2558 -- forward demodulation 2558,1209
  have eq2726 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) ◇ (X2 ◇ X2))) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq1209 eq2570 -- forward demodulation 2570,1209
  have eq2843 (X2 X3 X4 X6 : G) : ((X6 ◇ X3) ◇ X4) = (X6 ◇ (X4 ◇ ((X2 ◇ X2) ◇ X3))) := superpose eq1209 eq2718 -- forward demodulation 2718,1209
  have eq2850 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))))) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq480 eq2726 -- forward demodulation 2726,480
  have eq2935 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))))) ◇ sK0)) := superpose eq2843 eq2850 -- forward demodulation 2850,2843
  have eq2984 (X0 X1 : G) : sK0 ≠ (sK0 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))))) := superpose eq1209 eq2935 -- forward demodulation 2935,1209
  have eq3012 (X0 X1 : G) : sK0 ≠ ((sK0 ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) ◇ (X0 ◇ X0)) := superpose eq2843 eq2984 -- forward demodulation 2984,2843
  have eq3031 (X0 X1 : G) : sK0 ≠ (sK0 ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) := superpose eq1042 eq3012 -- forward demodulation 3012,1042
  have eq3042 (X1 : G) : sK0 ≠ ((sK0 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (X1 ◇ X1)) := superpose eq2843 eq3031 -- forward demodulation 3031,2843
  subsumption eq3042 eq1177

theorem Equation42323216_implies_Equation147979800 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation147979800 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation147980249_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation147980249 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)))) ◇ X3) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))) ◇ (X4 ◇ X0))) ◇ X3) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ (((X4 ◇ X4) ◇ X4) ◇ (((X2 ◇ X2) ◇ X2) ◇ X5))))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ X5) := superpose eq6 eq6 -- superposition 6,6
  have eq16 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X3 ◇ X2))) = X3 := superpose eq6 eq8 -- superposition 8,6
  have eq39 (X0 X1 X2 X3 X6 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X3) = (((X6 ◇ X6) ◇ (X1 ◇ X2)) ◇ X3) := superpose eq9 eq9 -- superposition 9,9
  have eq51 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X3) ◇ (((X1 ◇ X1) ◇ X1) ◇ X3)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq96 (X0 X1 X6 X7 : G) : (((X7 ◇ X7) ◇ X0) ◇ X6) = (((X1 ◇ X1) ◇ X0) ◇ X6) := superpose eq8 eq39 -- superposition 39,8
  have eq192 (X0 X1 X2 X3 X5 X6 : G) : (X2 ◇ (((X5 ◇ X5) ◇ X5) ◇ (((X1 ◇ X1) ◇ X1) ◇ X3))) = (((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X3) ◇ X6) ◇ (((X5 ◇ X5) ◇ X5) ◇ X6)) := superpose eq9 eq51 -- superposition 51,9
  have eq199 (X0 X1 X2 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X2)))) = X2 := superpose eq51 eq51 -- superposition 51,51
  have eq336 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq96 eq7 -- superposition 7,96
  have eq478 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq39 eq336 -- superposition 336,39
  have eq484 (X1 : G) : sK0 ≠ (sK1 ◇ (X1 ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (((X1 ◇ X1) ◇ X1) ◇ sK0)))) := superpose eq192 eq478 -- forward demodulation 478,192
  have eq889 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X1 ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (((X0 ◇ X0) ◇ X1) ◇ sK0)))) := superpose eq96 eq484 -- superposition 484,96
  have eq1052 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (X3 ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ X3) ◇ sK0)))) := superpose eq96 eq889 -- superposition 889,96
  have eq37994 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ X1)) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ sK0)))) := superpose eq16 eq1052 -- superposition 1052,16
  have eq38909 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X2 ◇ sK0)))) := superpose eq96 eq37994 -- superposition 37994,96
  have eq39902 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ X0) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ sK0)))) := superpose eq6 eq38909 -- superposition 38909,6
  subsumption eq39902 eq199

theorem Equation42323216_implies_Equation147980249 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation147980249 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation147980899 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation147980899 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation147980911_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation147980911 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X3 ◇ X3) ◇ X2) ◇ X3)))) ◇ X3) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ (((X3 ◇ X3) ◇ X2) ◇ X3))) ◇ (X4 ◇ X0))) ◇ X3) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ ((((((X5 ◇ X5) ◇ X2) ◇ X5) ◇ (((X5 ◇ X5) ◇ X2) ◇ X5)) ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X5))))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ X5) := superpose eq6 eq6 -- superposition 6,6
  have eq31 (X0 X1 X2 X3 X6 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X3) = (((X6 ◇ X6) ◇ (X1 ◇ X2)) ◇ X3) := superpose eq9 eq9 -- superposition 9,9
  have eq42 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X3) ◇ (((X3 ◇ X3) ◇ X1) ◇ X3)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq49 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X3) ◇ ((((((X4 ◇ X4) ◇ (X5 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X5) ◇ X4)))) ◇ X4) ◇ (((X4 ◇ X4) ◇ (X5 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X5) ◇ X4)))) ◇ X4)) ◇ X1) ◇ (((X4 ◇ X4) ◇ (X5 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X5) ◇ X4)))) ◇ X4))))) = X2 := superpose eq9 eq8 -- superposition 8,9
  have eq54 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X3) ◇ (((X3 ◇ X3) ◇ X1) ◇ X3)))) = X2 := superpose eq6 eq49 -- forward demodulation 49,6
  have eq70 (X0 X1 X6 X7 : G) : (((X1 ◇ X1) ◇ X0) ◇ X6) = (((X7 ◇ X7) ◇ X0) ◇ X6) := superpose eq8 eq31 -- superposition 31,8
  have eq172 (X0 X1 X2 X3 X4 : G) : ((((X3 ◇ X3) ◇ (X2 ◇ X4)) ◇ (X1 ◇ X1)) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X2) ◇ (X1 ◇ X1))) = X4 := superpose eq31 eq42 -- superposition 42,31
  have eq298 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq70 eq7 -- superposition 7,70
  have eq412 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ ((X0 ◇ X4) ◇ (((X4 ◇ X4) ◇ X3) ◇ X4))) = ((((X1 ◇ X1) ◇ X0) ◇ X5) ◇ (((X5 ◇ X5) ◇ (X2 ◇ X2)) ◇ X5)) := superpose eq54 eq42 -- superposition 42,54
  have eq437 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq70 eq298 -- superposition 298,70
  have eq28074 (X0 X1 X2 X3 : G) : sK0 ≠ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ sK0)) ◇ X2) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ X2)) := superpose eq412 eq437 -- superposition 437,412
  have eq28273 : sK0 ≠ sK0 := superpose eq172 eq28074 -- superposition 28074,172
  subsumption eq28273 rfl

theorem Equation42323216_implies_Equation147980911 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation147980911 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation147980917_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation147980917 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (((X3 ◇ X3) ◇ X2) ◇ X4)))) ◇ X4) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ (((X3 ◇ X3) ◇ X2) ◇ X4))) ◇ (X5 ◇ X0))) ◇ X4) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ (((X5 ◇ X5) ◇ X4) ◇ (((X6 ◇ X6) ◇ X2) ◇ X7))))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ X7) := superpose eq6 eq6 -- superposition 6,6
  have eq41 (X0 X1 X2 X3 X8 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X3) = (((X8 ◇ X8) ◇ (X1 ◇ X2)) ◇ X3) := superpose eq9 eq9 -- superposition 9,9
  have eq55 (X0 X1 X2 X3 X7 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X3) ◇ (((X7 ◇ X7) ◇ X1) ◇ X3)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq61 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X5 ◇ X5) ◇ (((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3)))) ◇ X4)) ◇ (((X7 ◇ X7) ◇ X6) ◇ (((X8 ◇ X8) ◇ X1) ◇ X4))) = X6 := superpose eq9 eq6 -- superposition 6,9
  have eq100 (X0 X1 X7 X8 : G) : (((X1 ◇ X1) ◇ X0) ◇ X7) = (((X8 ◇ X8) ◇ X0) ◇ X7) := superpose eq8 eq41 -- superposition 41,8
  have eq347 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq100 eq7 -- superposition 7,100
  have eq498 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X1) ◇ (((X4 ◇ X4) ◇ X2) ◇ sK0))))) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq9 eq347 -- superposition 347,9
  have eq3984 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 : G) : (((X6 ◇ X6) ◇ (((X7 ◇ X7) ◇ (X8 ◇ ((X9 ◇ X9) ◇ (X10 ◇ X10)))) ◇ X11)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X1) ◇ (((X4 ◇ X4) ◇ X2) ◇ X5))))) ◇ (((X12 ◇ X12) ◇ X8) ◇ X11))) = X5 := superpose eq9 eq61 -- superposition 61,9
  have eq4334 (X1 X2 X3 X4 X5 : G) : (X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X1) ◇ (((X4 ◇ X4) ◇ X2) ◇ X5)))) = X5 := superpose eq61 eq3984 -- forward demodulation 3984,61
  have eq23822 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ (((X1 ◇ X1) ◇ sK1) ◇ (((X2 ◇ X2) ◇ X0) ◇ sK0)))) := superpose eq55 eq498 -- superposition 498,55
  subsumption eq23822 eq4334

theorem Equation42323216_implies_Equation147980917 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation147980917 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation149944702 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation149944702 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation129428374_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation129428374
#print axioms HNAllLaws.Equation147976245_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation147976245
#print axioms HNAllLaws.Equation42323216_implies_Equation147976527
#print axioms HNAllLaws.Equation147979351_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation147979351
#print axioms HNAllLaws.Equation147979800_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation147979800
#print axioms HNAllLaws.Equation147980249_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation147980249
#print axioms HNAllLaws.Equation42323216_implies_Equation147980899
#print axioms HNAllLaws.Equation147980911_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation147980911
#print axioms HNAllLaws.Equation147980917_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation147980917
#print axioms HNAllLaws.Equation42323216_implies_Equation149944702
