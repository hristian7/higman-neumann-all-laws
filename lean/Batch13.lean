import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation113071420_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation113071420 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X4 ◇ X4) ◇ X2) = ((((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X2 ◇ X3)))) ◇ ((X5 ◇ X5) ◇ X1)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2))) ◇ (((X3 ◇ X3) ◇ X1) ◇ X4)) ◇ X0) ◇ ((X5 ◇ X5) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq10 eq10 -- superposition 10,10
  have eq12 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X1))) ◇ ((X2 ◇ X2) ◇ X0)) := superpose eq10 eq6 -- superposition 6,10
  have eq15 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X1)) := superpose eq10 eq6 -- superposition 6,10
  have eq17 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ X2) = (((X0 ◇ X0) ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X4 ◇ ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (X2 ◇ X4)))) ◇ ((X5 ◇ X5) ◇ X0)) := superpose eq10 eq8 -- superposition 8,10
  have eq21 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ X2) = ((((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))) ◇ (X3 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ X0)))) ◇ ((X5 ◇ X5) ◇ X3)) := superpose eq10 eq8 -- superposition 8,10
  have eq23 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ X0) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X3 ◇ X3))))) ◇ ((X4 ◇ X4) ◇ X2)) := superpose eq10 eq8 -- superposition 8,10
  have eq30 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X2 ◇ X2) ◇ (X3 ◇ X3)) = ((((X4 ◇ X4) ◇ (((X1 ◇ X1) ◇ (X5 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X5))) ◇ (X4 ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X6 ◇ X6) ◇ X4)) := superpose eq8 eq8 -- superposition 8,8
  have eq33 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((((X0 ◇ X0) ◇ X0) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) := superpose eq10 eq8 -- superposition 8,10
  have eq37 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((X2 ◇ X2) ◇ X1) := superpose eq8 eq8 -- superposition 8,8
  have eq38 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ ((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (X4 ◇ X1)) ◇ ((X2 ◇ X3) ◇ X4)))) ◇ ((X5 ◇ X5) ◇ X0)) ◇ (X6 ◇ X2)) ◇ ((X7 ◇ X7) ◇ X6)) = X3 := superpose eq8 eq6 -- superposition 6,8
  have eq40 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X2 ◇ X2) ◇ (X5 ◇ X6)) ◇ (X2 ◇ X5)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3)))) ◇ ((X4 ◇ X4) ◇ X0))) = X6 := superpose eq8 eq6 -- superposition 6,8
  have eq42 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X5 ◇ X5) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3)))) ◇ ((X4 ◇ X4) ◇ X0))) ◇ (X5 ◇ (X6 ◇ X6))) ◇ ((X7 ◇ X7) ◇ X5)) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq43 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X3 ◇ (X2 ◇ X2))) ◇ (X1 ◇ X3)) = (((X0 ◇ X0) ◇ X1) ◇ ((X4 ◇ X4) ◇ (X2 ◇ X2))) := superpose eq8 eq6 -- superposition 6,8
  have eq45 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X6 ◇ X6) ◇ X3) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X3 ◇ (((X1 ◇ X1) ◇ (X5 ◇ X4)) ◇ (X1 ◇ X5)))))) ◇ ((X7 ◇ X7) ◇ X2)) := superpose eq8 eq6 -- superposition 6,8
  have eq84 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq37 eq7 -- superposition 7,37
  have eq87 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X1)) = X1 := superpose eq37 eq6 -- superposition 6,37
  have eq107 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ (X3 ◇ X3))) ◇ ((X4 ◇ X4) ◇ X2)) = X1 := superpose eq37 eq6 -- superposition 6,37
  have eq108 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) := superpose eq37 eq10 -- superposition 10,37
  have eq152 (X0 X1 X2 : G) : ((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X2 := superpose eq10 eq9 -- superposition 9,10
  have eq160 (X0 X1 X2 : G) : (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X2 := superpose eq12 eq152 -- forward demodulation 152,12
  have eq161 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X2 := superpose eq108 eq160 -- forward demodulation 160,108
  have eq168 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq37 eq84 -- superposition 84,37
  have eq214 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq6 eq33 -- superposition 33,6
  have eq217 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = ((((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0)) := superpose eq10 eq33 -- superposition 33,10
  have eq257 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = (((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0)) := superpose eq108 eq217 -- forward demodulation 217,108
  have eq258 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq108 eq214 -- forward demodulation 214,108
  have eq261 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq108 eq257 -- forward demodulation 257,108
  have eq263 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq108 eq261 -- forward demodulation 261,108
  have eq287 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) = ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0)))) ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) := superpose eq33 eq12 -- superposition 12,33
  have eq322 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) := superpose eq12 eq37 -- superposition 37,12
  have eq335 (X0 X1 X2 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) := superpose eq258 eq322 -- forward demodulation 322,258
  have eq365 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) = ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0)))) ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) := superpose eq11 eq287 -- forward demodulation 287,11
  have eq387 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) = ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0)))) ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) := superpose eq11 eq365 -- forward demodulation 365,11
  have eq400 (X0 X2 X3 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) = ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) := superpose eq335 eq387 -- forward demodulation 387,335
  have eq406 (X0 X2 X3 : G) : ((X2 ◇ X2) ◇ (X2 ◇ X2)) = (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) := superpose eq263 eq400 -- forward demodulation 400,263
  have eq408 (X0 X2 X3 : G) : (X2 ◇ X2) = (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) := superpose eq263 eq406 -- forward demodulation 406,263
  have eq514 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) = ((((X3 ◇ X3) ◇ (X1 ◇ X1)) ◇ (X3 ◇ (X1 ◇ X1))) ◇ ((X4 ◇ X4) ◇ X3)) := superpose eq37 eq15 -- superposition 15,37
  have eq580 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) := superpose eq15 eq12 -- superposition 12,15
  have eq583 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X1 ◇ X1)) = (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) := superpose eq15 eq33 -- superposition 33,15
  have eq614 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X1 ◇ X1)) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) := superpose eq11 eq583 -- forward demodulation 583,11
  have eq617 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) = ((X3 ◇ X3) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) := superpose eq335 eq580 -- forward demodulation 580,335
  have eq641 (X1 X3 X4 : G) : (X1 ◇ X1) = ((((X3 ◇ X3) ◇ (X1 ◇ X1)) ◇ (X3 ◇ (X1 ◇ X1))) ◇ ((X4 ◇ X4) ◇ X3)) := superpose eq335 eq514 -- forward demodulation 514,335
  have eq646 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X1 ◇ X1)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) := superpose eq11 eq614 -- forward demodulation 614,11
  have eq649 (X0 X1 X2 X3 : G) : (X1 ◇ X1) = ((X3 ◇ X3) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) := superpose eq408 eq617 -- forward demodulation 617,408
  have eq657 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X1 ◇ X1)) = ((X1 ◇ X1) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0))) := superpose eq263 eq646 -- forward demodulation 646,263
  have eq660 (X1 X3 : G) : (X1 ◇ X1) = ((X3 ◇ X3) ◇ (X1 ◇ X1)) := superpose eq649 eq657 -- forward demodulation 657,649
  have eq813 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ X3) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X1))) = (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1))) ◇ ((X2 ◇ X2) ◇ X0)) ◇ (X3 ◇ (X1 ◇ X1))) := superpose eq15 eq43 -- superposition 43,15
  have eq1189 (X1 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ X3) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X1))) = ((X1 ◇ X1) ◇ (X3 ◇ (X1 ◇ X1))) := superpose eq641 eq813 -- forward demodulation 813,641
  have eq1321 (X1 X3 X4 : G) : (((X4 ◇ X4) ◇ X3) ◇ (X1 ◇ X1)) = ((X1 ◇ X1) ◇ (X3 ◇ (X1 ◇ X1))) := superpose eq660 eq1189 -- forward demodulation 1189,660
  have eq1637 (X0 X1 X2 X3 X4 : G) : (X3 ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X0 ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ ((X4 ◇ X4) ◇ X0))) = X3 := superpose eq21 eq10 -- superposition 10,21
  have eq1641 (X0 X1 X2 X3 X4 X6 : G) : ((((X3 ◇ X3) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X0 ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X6)) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)) = X6 := superpose eq21 eq161 -- superposition 161,21
  have eq1676 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) = ((((X4 ◇ X4) ◇ (((X1 ◇ X1) ◇ X3) ◇ (X1 ◇ X3))) ◇ (X4 ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X4)) := superpose eq21 eq8 -- superposition 8,21
  have eq1704 (X0 X1 X3 X4 X5 : G) : (X3 ◇ X3) = ((((X4 ◇ X4) ◇ (((X1 ◇ X1) ◇ X3) ◇ (X1 ◇ X3))) ◇ (X4 ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X4)) := superpose eq258 eq1676 -- forward demodulation 1676,258
  have eq1739 (X0 X1 X2 X3 X4 X6 : G) : (((X3 ◇ X3) ◇ ((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X0 ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X6) ◇ (X3 ◇ X3))) ◇ (X3 ◇ X3)) = X6 := superpose eq1321 eq1641 -- forward demodulation 1641,1321
  have eq1743 (X0 X1 X2 X3 X4 : G) : (X3 ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X0 ◇ (((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ ((X4 ◇ X4) ◇ X0))) = X3 := superpose eq660 eq1637 -- forward demodulation 1637,660
  have eq1876 (X0 X1 X2 X3 X4 X6 : G) : ((X3 ◇ X3) ◇ (((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X0 ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X6) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3))) = X6 := superpose eq1321 eq1739 -- forward demodulation 1739,1321
  have eq1880 (X2 X3 : G) : (X3 ◇ (X2 ◇ X2)) = X3 := superpose eq107 eq1743 -- forward demodulation 1743,107
  have eq1958 (X0 X1 X2 X3 X4 X6 : G) : ((X3 ◇ X3) ◇ (((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X0 ◇ (((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X6) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3))) = X6 := superpose eq660 eq1876 -- forward demodulation 1876,660
  have eq2014 (X0 X1 X2 X3 X4 X6 : G) : ((X3 ◇ X3) ◇ ((((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X0 ◇ (((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X6) ◇ (X3 ◇ X3))) = X6 := superpose eq1880 eq1958 -- forward demodulation 1958,1880
  have eq2051 (X0 X1 X2 X3 X4 X6 : G) : ((X3 ◇ X3) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (X0 ◇ (((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X6)) = X6 := superpose eq1880 eq2014 -- forward demodulation 2014,1880
  have eq2068 (X2 X3 X6 : G) : ((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X6)) = X6 := superpose eq107 eq2051 -- forward demodulation 2051,107
  have eq2266 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ X2) ◇ ((X6 ◇ X6) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X3 ◇ X3) ◇ ((X1 ◇ X1) ◇ (X1 ◇ (X4 ◇ X4))))))) := superpose eq23 eq43 -- superposition 43,23
  have eq2287 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ X2) ◇ ((X6 ◇ X6) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (X1 ◇ (X4 ◇ X4))))) := superpose eq2068 eq2266 -- forward demodulation 2266,2068
  have eq2458 (X0 X1 X2 X3 X5 X6 : G) : (((X5 ◇ X5) ◇ X2) ◇ ((X6 ◇ X6) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X1))) := superpose eq1880 eq2287 -- forward demodulation 2287,1880
  have eq2616 (X0 X1 X2 X3 X5 X6 : G) : (((X5 ◇ X5) ◇ X2) ◇ ((X6 ◇ X6) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ ((X1 ◇ X1) ◇ X1))) := superpose eq258 eq2458 -- forward demodulation 2458,258
  have eq2715 (X1 X2 X3 X5 X6 : G) : (((X5 ◇ X5) ◇ X2) ◇ ((X6 ◇ X6) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) = (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ X1))) := superpose eq2068 eq2616 -- forward demodulation 2616,2068
  have eq2783 (X1 X2 X3 X5 : G) : (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ X1))) = (((X5 ◇ X5) ◇ X2) ◇ (X3 ◇ X3)) := superpose eq258 eq2715 -- forward demodulation 2715,258
  have eq2823 (X1 X2 X5 : G) : ((X5 ◇ X5) ◇ X2) = (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ X1))) := superpose eq1880 eq2783 -- forward demodulation 2783,1880
  have eq4550 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X2 ◇ X2)))) = (((X3 ◇ X3) ◇ (X3 ◇ (((((X0 ◇ X0) ◇ (X0 ◇ (X2 ◇ X2))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X2 ◇ X2)))) ◇ (((X4 ◇ X4) ◇ X0) ◇ ((X5 ◇ X5) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ ((X6 ◇ X6) ◇ X3)) := superpose eq12 eq17 -- superposition 17,12
  have eq4870 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X2 ◇ X2)))) = (((X3 ◇ X3) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X4 ◇ X4) ◇ X0) ◇ ((X5 ◇ X5) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ ((X6 ◇ X6) ◇ X3)) := superpose eq1321 eq4550 -- forward demodulation 4550,1321
  have eq5084 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X2 ◇ X2)))) = (((X3 ◇ X3) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X4 ◇ X4) ◇ X0) ◇ ((X5 ◇ X5) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))))))) ◇ ((X6 ◇ X6) ◇ X3)) := superpose eq1880 eq4870 -- forward demodulation 4870,1880
  have eq5250 (X0 X1 X2 X3 X4 X6 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X2 ◇ X2)))) = (((X3 ◇ X3) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X3 ◇ X3))))) ◇ ((X6 ◇ X6) ◇ X3)) := superpose eq258 eq5084 -- forward demodulation 5084,258
  have eq5371 (X0 X1 X2 X3 X4 X6 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X2 ◇ X2)))) = (((X3 ◇ X3) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ X4) ◇ X0)))) ◇ ((X6 ◇ X6) ◇ X3)) := superpose eq1880 eq5250 -- forward demodulation 5250,1880
  have eq5447 (X0 X1 X2 X3 X6 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X2 ◇ X2)))) = (((X3 ◇ X3) ◇ (X3 ◇ X0)) ◇ ((X6 ◇ X6) ◇ X3)) := superpose eq87 eq5371 -- forward demodulation 5371,87
  have eq5489 (X0 X2 X3 X6 : G) : (X0 ◇ (X2 ◇ X2)) = (((X3 ◇ X3) ◇ (X3 ◇ X0)) ◇ ((X6 ◇ X6) ◇ X3)) := superpose eq2068 eq5447 -- forward demodulation 5447,2068
  have eq5504 (X0 X3 X6 : G) : (((X3 ◇ X3) ◇ (X3 ◇ X0)) ◇ ((X6 ◇ X6) ◇ X3)) = X0 := superpose eq1880 eq5489 -- forward demodulation 5489,1880
  have eq5799 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0)) ◇ (X6 ◇ X3)) ◇ ((X7 ◇ X7) ◇ X6)) = X3 := superpose eq30 eq6 -- superposition 6,30
  have eq5862 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (((((((X6 ◇ X6) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))) ◇ (X6 ◇ (X7 ◇ X7))) ◇ (((X6 ◇ X6) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))) ◇ (X6 ◇ (X7 ◇ X7)))) ◇ (((X8 ◇ X8) ◇ X6) ◇ X9)) ◇ (X3 ◇ X3)) ◇ ((X10 ◇ X10) ◇ (((X6 ◇ X6) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))) ◇ (X6 ◇ (X7 ◇ X7))))) = X9 := superpose eq30 eq9 -- superposition 9,30
  have eq5863 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0)))) ◇ (((X8 ◇ X8) ◇ (X6 ◇ X6)) ◇ X9)) ◇ X7) ◇ ((X10 ◇ X10) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))))) = X9 := superpose eq30 eq9 -- superposition 9,30
  have eq5915 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0)))) ◇ (((X8 ◇ X8) ◇ (X6 ◇ X6)) ◇ X9)) ◇ X7) ◇ ((X10 ◇ X10) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))))) = X9 := superpose eq1880 eq5863 -- forward demodulation 5863,1880
  have eq5916 (X0 X1 X2 X3 X4 X5 X6 X8 X9 X10 : G) : (((((((X6 ◇ X6) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))) ◇ X6) ◇ (((X6 ◇ X6) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))) ◇ X6)) ◇ (((X8 ◇ X8) ◇ X6) ◇ X9)) ◇ (X3 ◇ X3)) ◇ ((X10 ◇ X10) ◇ (((X6 ◇ X6) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))) ◇ X6))) = X9 := superpose eq1880 eq5862 -- forward demodulation 5862,1880
  have eq5977 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0)) ◇ (X6 ◇ X3)) ◇ ((X7 ◇ X7) ◇ X6)) = X3 := superpose eq1880 eq5799 -- forward demodulation 5799,1880
  have eq6173 (X2 X3 X6 X7 X8 X9 X10 : G) : ((((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)) ◇ (X2 ◇ X2)) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)) ◇ (X2 ◇ X2))) ◇ (((X8 ◇ X8) ◇ (X6 ◇ X6)) ◇ X9)) ◇ X7) ◇ ((X10 ◇ X10) ◇ ((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)) ◇ (X2 ◇ X2)))) = X9 := superpose eq1704 eq5915 -- forward demodulation 5915,1704
  have eq6174 (X0 X1 X2 X3 X4 X5 X6 X8 X9 X10 : G) : (((((((X6 ◇ X6) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))) ◇ X6) ◇ (((X6 ◇ X6) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))) ◇ X6)) ◇ (((X8 ◇ X8) ◇ X6) ◇ X9)) ◇ (X3 ◇ X3)) ◇ ((X10 ◇ X10) ◇ (((X6 ◇ X6) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ X2))) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X1))) ◇ ((X5 ◇ X5) ◇ X0))) ◇ X6))) = X9 := superpose eq1880 eq5916 -- forward demodulation 5916,1880
  have eq6234 (X2 X3 X6 X7 : G) : (((X2 ◇ X2) ◇ (X6 ◇ X3)) ◇ ((X7 ◇ X7) ◇ X6)) = X3 := superpose eq1704 eq5977 -- forward demodulation 5977,1704
  have eq6414 (X3 X6 X7 X8 X9 X10 : G) : (((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7))) ◇ (((X8 ◇ X8) ◇ (X6 ◇ X6)) ◇ X9)) ◇ X7) ◇ ((X10 ◇ X10) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)))) = X9 := superpose eq1880 eq6173 -- forward demodulation 6173,1880
  have eq6415 (X2 X3 X6 X8 X9 X10 : G) : (((((((X6 ◇ X6) ◇ (X2 ◇ X2)) ◇ X6) ◇ (((X6 ◇ X6) ◇ (X2 ◇ X2)) ◇ X6)) ◇ (((X8 ◇ X8) ◇ X6) ◇ X9)) ◇ (X3 ◇ X3)) ◇ ((X10 ◇ X10) ◇ (((X6 ◇ X6) ◇ (X2 ◇ X2)) ◇ X6))) = X9 := superpose eq1704 eq6174 -- forward demodulation 6174,1704
  have eq6608 (X3 X6 X7 X8 X9 : G) : (((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7))) ◇ (((X8 ◇ X8) ◇ (X6 ◇ X6)) ◇ X9)) ◇ X7) ◇ ((X3 ◇ X3) ◇ X7)) = X9 := superpose eq2068 eq6414 -- forward demodulation 6414,2068
  have eq6609 (X2 X3 X6 X8 X9 X10 : G) : ((((((X2 ◇ X2) ◇ X6) ◇ ((X2 ◇ X2) ◇ X6)) ◇ (((X8 ◇ X8) ◇ X6) ◇ X9)) ◇ (X3 ◇ X3)) ◇ ((X10 ◇ X10) ◇ ((X2 ◇ X2) ◇ X6))) = X9 := superpose eq660 eq6415 -- forward demodulation 6415,660
  have eq6765 (X3 X6 X7 X9 : G) : (((((((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7)) ◇ (((X6 ◇ X6) ◇ (X6 ◇ X6)) ◇ ((X3 ◇ X3) ◇ X7))) ◇ ((X6 ◇ X6) ◇ X9)) ◇ X7) ◇ ((X3 ◇ X3) ◇ X7)) = X9 := superpose eq660 eq6608 -- forward demodulation 6608,660
  have eq6766 (X2 X3 X6 X8 X9 : G) : ((((((X2 ◇ X2) ◇ X6) ◇ ((X2 ◇ X2) ◇ X6)) ◇ (((X8 ◇ X8) ◇ X6) ◇ X9)) ◇ (X3 ◇ X3)) ◇ X6) = X9 := superpose eq2068 eq6609 -- forward demodulation 6609,2068
  have eq6870 (X3 X7 X9 : G) : ((X9 ◇ X7) ◇ ((X3 ◇ X3) ◇ X7)) = X9 := superpose eq2068 eq6765 -- forward demodulation 6765,2068
  have eq6871 (X2 X6 X8 X9 : G) : (((((X2 ◇ X2) ◇ X6) ◇ ((X2 ◇ X2) ◇ X6)) ◇ (((X8 ◇ X8) ◇ X6) ◇ X9)) ◇ X6) = X9 := superpose eq1880 eq6766 -- forward demodulation 6766,1880
  have eq6916 (X2 X6 X8 X9 : G) : (((X2 ◇ X2) ◇ (((X8 ◇ X8) ◇ X6) ◇ X9)) ◇ X6) = X9 := superpose eq6870 eq6871 -- forward demodulation 6871,6870
  have eq7003 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((((X5 ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (X1 ◇ X2)))) ◇ ((X4 ◇ X4) ◇ X0))) ◇ (X5 ◇ (X6 ◇ X6))) ◇ ((((X7 ◇ X7) ◇ X8) ◇ (X7 ◇ (((X5 ◇ X5) ◇ (X9 ◇ X8)) ◇ (X5 ◇ X9)))) ◇ ((X10 ◇ X10) ◇ X7))) = X1 := superpose eq17 eq40 -- superposition 40,17
  have eq7043 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ X0)) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ X0)) ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ X3)) ◇ X0) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (X4 ◇ ((((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ X0)) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ X0)) ◇ (X1 ◇ X1))) ◇ (X6 ◇ X5)) ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ X0)) ◇ (X1 ◇ X1)) ◇ X6)))) ◇ ((X7 ◇ X7) ◇ X4))) = X3 := superpose eq161 eq40 -- superposition 40,161
  have eq7598 (X0 X1 X3 X4 X5 X6 X7 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X3)) ◇ X0) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (X4 ◇ (((X0 ◇ X0) ◇ (X6 ◇ X5)) ◇ (X0 ◇ X6)))) ◇ ((X7 ◇ X7) ◇ X4))) = X3 := superpose eq6916 eq7043 -- forward demodulation 7043,6916
  have eq7627 (X0 X1 X2 X3 X4 X5 X7 X8 X9 X10 : G) : ((((X5 ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (X1 ◇ X2)))) ◇ ((X4 ◇ X4) ◇ X0))) ◇ X5) ◇ ((((X7 ◇ X7) ◇ X8) ◇ (X7 ◇ (((X5 ◇ X5) ◇ (X9 ◇ X8)) ◇ (X5 ◇ X9)))) ◇ ((X10 ◇ X10) ◇ X7))) = X1 := superpose eq1880 eq7003 -- forward demodulation 7003,1880
  have eq7841 (X0 X3 X4 X5 X6 X7 : G) : ((X3 ◇ X0) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (X4 ◇ (((X0 ◇ X0) ◇ (X6 ◇ X5)) ◇ (X0 ◇ X6)))) ◇ ((X7 ◇ X7) ◇ X4))) = X3 := superpose eq2068 eq7598 -- forward demodulation 7598,2068
  have eq7866 (X0 X1 X2 X3 X5 X7 X8 X9 X10 : G) : ((((X5 ◇ X5) ◇ (((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (X1 ◇ X2))) ◇ X5) ◇ ((((X7 ◇ X7) ◇ X8) ◇ (X7 ◇ (((X5 ◇ X5) ◇ (X9 ◇ X8)) ◇ (X5 ◇ X9)))) ◇ ((X10 ◇ X10) ◇ X7))) = X1 := superpose eq5504 eq7627 -- forward demodulation 7627,5504
  have eq8022 (X0 X1 X2 X3 X5 : G) : ((X5 ◇ X5) ◇ (((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (X1 ◇ X2))) = X1 := superpose eq7841 eq7866 -- forward demodulation 7866,7841
  have eq8105 (X0 X1 X2 X5 : G) : ((X5 ◇ X5) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (X1 ◇ X2))) = X1 := superpose eq258 eq8022 -- forward demodulation 8022,258
  have eq8142 (X1 X2 X5 : G) : ((X5 ◇ X5) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ X2))) = X1 := superpose eq1880 eq8105 -- forward demodulation 8105,1880
  have eq9479 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X2 ◇ X2) ◇ ((((((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ X5)))) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ X5))))) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X6 ◇ X6) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ X5))))))) ◇ (X2 ◇ (X7 ◇ X7))) ◇ ((X8 ◇ X8) ◇ X2)) = X3 := superpose eq21 eq42 -- superposition 42,21
  have eq9533 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ (((X3 ◇ X3) ◇ (X4 ◇ X2)) ◇ (X3 ◇ X4)))) ◇ ((X5 ◇ X5) ◇ X1))) ◇ (X6 ◇ (X7 ◇ X7))) ◇ ((X8 ◇ X8) ◇ X6)) = X3 := superpose eq37 eq42 -- superposition 42,37
  have eq9610 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X5 ◇ X4)) ◇ (X0 ◇ X5)))) ◇ ((X6 ◇ X6) ◇ X3))) ◇ (X2 ◇ (X7 ◇ X7)))) = ((((X8 ◇ X8) ◇ ((X9 ◇ X9) ◇ (((X10 ◇ X10) ◇ X2) ◇ ((X10 ◇ X10) ◇ X2)))) ◇ (X8 ◇ ((((((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X5 ◇ X4)) ◇ (X0 ◇ X5)))) ◇ ((X6 ◇ X6) ◇ X3))) ◇ (X2 ◇ (X7 ◇ X7))) ◇ (((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X5 ◇ X4)) ◇ (X0 ◇ X5)))) ◇ ((X6 ◇ X6) ◇ X3))) ◇ (X2 ◇ (X7 ◇ X7)))) ◇ ((X10 ◇ X10) ◇ X2)) ◇ X0))) ◇ ((X11 ◇ X11) ◇ X8)) := superpose eq42 eq21 -- superposition 21,42
  have eq9631 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X5 ◇ X4)) ◇ (X0 ◇ X5)))) ◇ ((X6 ◇ X6) ◇ X3))) ◇ (X2 ◇ (X7 ◇ X7)))) = ((((X8 ◇ X8) ◇ ((X9 ◇ X9) ◇ (((X10 ◇ X10) ◇ X2) ◇ ((X10 ◇ X10) ◇ X2)))) ◇ (X8 ◇ (X2 ◇ X0))) ◇ ((X11 ◇ X11) ◇ X8)) := superpose eq2068 eq9610 -- forward demodulation 9610,2068
  have eq9700 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : ((((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ (((X3 ◇ X3) ◇ (X4 ◇ X2)) ◇ (X3 ◇ X4)))) ◇ ((X5 ◇ X5) ◇ X1))) ◇ X6) ◇ ((X8 ◇ X8) ◇ X6)) = X3 := superpose eq1880 eq9533 -- forward demodulation 9533,1880
  have eq9748 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : ((((X2 ◇ X2) ◇ ((((((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ X5)))) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ X5))))) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X6 ◇ X6) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ X5))))))) ◇ X2) ◇ ((X8 ◇ X8) ◇ X2)) = X3 := superpose eq1880 eq9479 -- forward demodulation 9479,1880
  have eq9880 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X10 X11 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X5 ◇ X4)) ◇ (X0 ◇ X5)))) ◇ ((X6 ◇ X6) ◇ X3))) ◇ (X2 ◇ (X7 ◇ X7)))) = (((((X10 ◇ X10) ◇ X2) ◇ ((X10 ◇ X10) ◇ X2)) ◇ (X8 ◇ (X2 ◇ X0))) ◇ ((X11 ◇ X11) ◇ X8)) := superpose eq335 eq9631 -- forward demodulation 9631,335
  have eq9932 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ (((X3 ◇ X3) ◇ (X4 ◇ X2)) ◇ (X3 ◇ X4)))) ◇ ((X5 ◇ X5) ◇ X1))) = X3 := superpose eq6870 eq9700 -- forward demodulation 9700,6870
  have eq9980 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X2 ◇ X2) ◇ ((((((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ X5)))) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ X5))))) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X6 ◇ X6) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ X5))))))) = X3 := superpose eq6870 eq9748 -- forward demodulation 9748,6870
  have eq10110 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X2 ◇ X0) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X5 ◇ X4)) ◇ (X0 ◇ X5)))) ◇ ((X6 ◇ X6) ◇ X3))) ◇ (X2 ◇ (X7 ◇ X7)))) := superpose eq6234 eq9880 -- forward demodulation 9880,6234
  have eq10204 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X2 ◇ X2) ◇ ((((((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ X1) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ X1)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X6 ◇ X6) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ X1)))) = X3 := superpose eq8142 eq9980 -- forward demodulation 9980,8142
  have eq10321 (X0 X1 X2 X3 X4 X5 X6 : G) : (X2 ◇ X0) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X5 ◇ X4)) ◇ (X0 ◇ X5)))) ◇ ((X6 ◇ X6) ◇ X3))) ◇ X2)) := superpose eq1880 eq10110 -- forward demodulation 10110,1880
  have eq10400 (X0 X1 X2 X3 X5 X6 : G) : ((X2 ◇ X2) ◇ ((((((X5 ◇ X5) ◇ X1) ◇ ((X5 ◇ X5) ◇ X1)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X5) ◇ X1)))) = X3 := superpose eq335 eq10204 -- forward demodulation 10204,335
  have eq10499 (X0 X1 X2 : G) : (X2 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X2)) := superpose eq9932 eq10321 -- forward demodulation 10321,9932
  have eq10551 (X0 X1 X2 X3 X5 : G) : ((X2 ◇ X2) ◇ ((((((X5 ◇ X5) ◇ X1) ◇ ((X5 ◇ X5) ◇ X1)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1)) = X3 := superpose eq2068 eq10400 -- forward demodulation 10400,2068
  have eq10635 (X0 X1 X3 X5 : G) : (X1 ◇ (((((X5 ◇ X5) ◇ X1) ◇ ((X5 ◇ X5) ◇ X1)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1))) = X3 := superpose eq10499 eq10551 -- forward demodulation 10551,10499
  have eq10680 (X0 X1 X3 X5 : G) : (X1 ◇ (((X5 ◇ X5) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1))) = X3 := superpose eq6870 eq10635 -- forward demodulation 10635,6870
  have eq11223 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (((((((((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3))) ◇ ((X4 ◇ X4) ◇ X5)) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (((X1 ◇ X1) ◇ X6) ◇ (X1 ◇ (((X5 ◇ X5) ◇ (X7 ◇ X6)) ◇ (X5 ◇ X7)))))) ◇ (((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3))) ◇ ((X4 ◇ X4) ◇ X5)) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (((X1 ◇ X1) ◇ X6) ◇ (X1 ◇ (((X5 ◇ X5) ◇ (X7 ◇ X6)) ◇ (X5 ◇ X7))))))) ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X8 ◇ X8) ◇ (((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3))) ◇ ((X4 ◇ X4) ◇ X5)) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (((X1 ◇ X1) ◇ X6) ◇ (X1 ◇ (((X5 ◇ X5) ◇ (X7 ◇ X6)) ◇ (X5 ◇ X7)))))))) ◇ (X9 ◇ X2)) ◇ ((X10 ◇ X10) ◇ X9)) = X3 := superpose eq45 eq38 -- superposition 38,45
  have eq11225 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 : G) : ((((((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ (((X4 ◇ X4) ◇ (X6 ◇ X5)) ◇ (X4 ◇ X6)))))) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ (((X4 ◇ X4) ◇ (X6 ◇ X5)) ◇ (X4 ◇ X6))))))) ◇ ((((X7 ◇ X7) ◇ X8) ◇ (X7 ◇ (((X9 ◇ X9) ◇ (X10 ◇ X8)) ◇ (X9 ◇ X10)))) ◇ ((X11 ◇ X11) ◇ X7))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X12 ◇ X12) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ (((X4 ◇ X4) ◇ (X6 ◇ X5)) ◇ (X4 ◇ X6)))))))) = X9 := superpose eq45 eq42 -- superposition 42,45
  have eq11274 (X0 X1 X2 X4 X5 X6 X7 X8 X9 X10 X11 X12 : G) : (((((X4 ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ (((X4 ◇ X4) ◇ (X6 ◇ X5)) ◇ (X4 ◇ X6)))))) ◇ (X4 ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ (((X4 ◇ X4) ◇ (X6 ◇ X5)) ◇ (X4 ◇ X6))))))) ◇ ((((X7 ◇ X7) ◇ X8) ◇ (X7 ◇ (((X9 ◇ X9) ◇ (X10 ◇ X8)) ◇ (X9 ◇ X10)))) ◇ ((X11 ◇ X11) ◇ X7))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X12 ◇ X12) ◇ (X4 ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ (((X4 ◇ X4) ◇ (X6 ◇ X5)) ◇ (X4 ◇ X6)))))))) = X9 := superpose eq2068 eq11225 -- forward demodulation 11225,2068
  have eq11276 (X0 X1 X2 X3 X5 X6 X7 X8 X9 X10 : G) : (((((((X5 ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (((X1 ◇ X1) ◇ X6) ◇ (X1 ◇ (((X5 ◇ X5) ◇ (X7 ◇ X6)) ◇ (X5 ◇ X7)))))) ◇ (X5 ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (((X1 ◇ X1) ◇ X6) ◇ (X1 ◇ (((X5 ◇ X5) ◇ (X7 ◇ X6)) ◇ (X5 ◇ X7))))))) ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X8 ◇ X8) ◇ (X5 ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (((X1 ◇ X1) ◇ X6) ◇ (X1 ◇ (((X5 ◇ X5) ◇ (X7 ◇ X6)) ◇ (X5 ◇ X7)))))))) ◇ (X9 ◇ X2)) ◇ ((X10 ◇ X10) ◇ X9)) = X3 := superpose eq2068 eq11223 -- forward demodulation 11223,2068
  have eq11698 (X0 X1 X2 X4 X5 X6 X9 X12 : G) : ((X9 ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X12 ◇ X12) ◇ (X4 ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X1 ◇ (((X4 ◇ X4) ◇ (X6 ◇ X5)) ◇ (X4 ◇ X6)))))))) = X9 := superpose eq9932 eq11274 -- forward demodulation 11274,9932
  have eq11700 (X0 X1 X2 X3 X5 X6 X7 X8 X9 X10 : G) : (((((X3 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X8 ◇ X8) ◇ (X5 ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (((X1 ◇ X1) ◇ X6) ◇ (X1 ◇ (((X5 ◇ X5) ◇ (X7 ◇ X6)) ◇ (X5 ◇ X7)))))))) ◇ (X9 ◇ X2)) ◇ ((X10 ◇ X10) ◇ X9)) = X3 := superpose eq10499 eq11276 -- forward demodulation 11276,10499
  have eq12047 (X2 X3 X9 X10 : G) : (((X3 ◇ X2) ◇ (X9 ◇ X2)) ◇ ((X10 ◇ X10) ◇ X9)) = X3 := superpose eq11698 eq11700 -- forward demodulation 11700,11698
  have eq51842 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ sK1) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK0) ◇ sK2)))) := superpose eq10499 eq168 -- superposition 168,10499
  have eq57433 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (X0 ◇ (((((X1 ◇ X1) ◇ sK1) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK0) ◇ sK2)) ◇ ((X0 ◇ X0) ◇ X0)))) := superpose eq2823 eq51842 -- superposition 51842,2823
  have eq57968 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (X1 ◇ (((((X2 ◇ X2) ◇ sK1) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK0) ◇ sK2)) ◇ ((X0 ◇ X0) ◇ X1)))) := superpose eq37 eq57433 -- superposition 57433,37
  have eq64212 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq12047 eq57968 -- superposition 57968,12047
  subsumption eq64212 eq10680

theorem Equation42323216_implies_Equation113071420 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation113071420 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation113072228_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation113072228 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ X4) = ((((X1 ◇ X1) ◇ X0) ◇ (X5 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)))) ◇ ((((X0 ◇ X0) ◇ X4) ◇ ((X0 ◇ X0) ◇ X4)) ◇ X5)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3)) ◇ X0) ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X0)) ◇ (X2 ◇ X5)))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 : G) : (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X1)) := superpose eq10 eq6 -- superposition 6,10
  have eq12 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2)) ◇ (X0 ◇ X0)) = X0 := superpose eq10 eq6 -- superposition 6,10
  have eq13 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) = X2 := superpose eq10 eq6 -- superposition 6,10
  have eq14 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2)) := superpose eq10 eq6 -- superposition 6,10
  have eq23 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2) ◇ X3)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) = X3 := superpose eq10 eq9 -- superposition 9,10
  have eq74 (X0 X1 X2 : G) : (X0 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)))) = X0 := superpose eq12 eq9 -- superposition 9,12
  have eq95 (X0 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq14 eq12 -- superposition 12,14
  have eq105 (X0 X1 : G) : (X1 ◇ X1) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0))) := superpose eq14 eq13 -- superposition 13,14
  have eq198 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ X2)) := superpose eq95 eq8 -- superposition 8,95
  have eq200 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq95 eq6 -- superposition 6,95
  have eq234 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X2)) := superpose eq105 eq198 -- forward demodulation 198,105
  have eq243 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq10 eq11 -- superposition 11,10
  have eq265 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq234 eq243 -- forward demodulation 243,234
  have eq269 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq200 eq265 -- forward demodulation 265,200
  have eq290 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1)) = X0 := superpose eq269 eq6 -- superposition 6,269
  have eq292 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq269 eq10 -- superposition 10,269
  have eq295 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) = X2 := superpose eq269 eq13 -- superposition 13,269
  have eq296 (X0 X1 X2 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) := superpose eq269 eq14 -- superposition 14,269
  have eq303 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X0)) := superpose eq269 eq13 -- superposition 13,269
  have eq304 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X0 ◇ X0)) = X0 := superpose eq269 eq6 -- superposition 6,269
  have eq362 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) := superpose eq269 eq303 -- forward demodulation 303,269
  have eq366 (X0 X1 X2 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)) := superpose eq269 eq296 -- forward demodulation 296,269
  have eq389 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq269 eq362 -- forward demodulation 362,269
  have eq926 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq269 eq290 -- superposition 290,269
  have eq960 (X0 X1 : G) : ((X0 ◇ (X1 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X1)) = X0 := superpose eq290 eq6 -- superposition 6,290
  have eq3262 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X0) = ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))))) := superpose eq13 eq23 -- superposition 23,13
  have eq3418 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) = ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) := superpose eq269 eq3262 -- forward demodulation 3262,269
  have eq3500 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) = ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0))) := superpose eq10 eq3418 -- forward demodulation 3418,10
  have eq3550 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq269 eq3500 -- forward demodulation 3500,269
  have eq3587 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq389 eq3550 -- forward demodulation 3550,389
  have eq3607 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X0) := superpose eq926 eq3587 -- forward demodulation 3587,926
  have eq4383 (X0 X1 : G) : (X1 ◇ X1) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq14 eq295 -- superposition 295,14
  have eq4409 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0))) := superpose eq269 eq4383 -- forward demodulation 4383,269
  have eq4416 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq269 eq4409 -- forward demodulation 4409,269
  have eq4418 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq269 eq4416 -- forward demodulation 4416,269
  have eq4572 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ X0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) := superpose eq4418 eq295 -- superposition 295,4418
  have eq4600 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) := superpose eq269 eq4572 -- forward demodulation 4572,269
  have eq4801 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq4600 eq4600 -- superposition 4600,4600
  have eq4807 (X0 X1 : G) : (X1 ◇ X1) = (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X0)) := superpose eq4418 eq4600 -- superposition 4600,4418
  have eq4855 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq926 eq4801 -- forward demodulation 4801,926
  have eq5748 (X0 X1 : G) : (((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) = (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X0)) := superpose eq366 eq4600 -- superposition 4600,366
  have eq5753 (X0 X1 : G) : (X1 ◇ X1) = (((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) := superpose eq4807 eq5748 -- forward demodulation 5748,4807
  have eq6018 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0)) := superpose eq5753 eq292 -- superposition 292,5753
  have eq6219 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X0)) = X1 := superpose eq6018 eq6 -- superposition 6,6018
  have eq6558 (X0 X1 : G) : (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X1)) ◇ (X0 ◇ X0)) = X1 := superpose eq4418 eq6219 -- superposition 6219,4418
  have eq6615 (X0 X1 : G) : (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X1)) ◇ (X0 ◇ X0)) = X1 := superpose eq5753 eq6558 -- forward demodulation 6558,5753
  have eq6627 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X1)) = X1 := superpose eq6018 eq6615 -- forward demodulation 6615,6018
  have eq6919 (X0 X1 : G) : ((X0 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0)) = X0 := superpose eq6627 eq304 -- superposition 304,6627
  have eq6928 (X0 X1 : G) : ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) = X0 := superpose eq4418 eq6919 -- forward demodulation 6919,4418
  have eq7117 (X0 X1 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) := superpose eq269 eq6928 -- superposition 6928,269
  have eq7201 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq6018 eq7117 -- forward demodulation 7117,6018
  have eq7529 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X1) := superpose eq7201 eq3607 -- superposition 3607,7201
  have eq7534 (X0 X1 : G) : (X1 ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))))) = X1 := superpose eq7201 eq74 -- superposition 74,7201
  have eq7623 (X0 X1 X2 : G) : (X2 ◇ X2) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) := superpose eq7201 eq304 -- superposition 304,7201
  have eq7627 (X0 X1 X2 : G) : (X2 ◇ X2) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) ◇ (X2 ◇ X2)) := superpose eq269 eq7623 -- forward demodulation 7623,269
  have eq7658 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq4855 eq7534 -- forward demodulation 7534,4855
  have eq7660 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = ((X0 ◇ X0) ◇ X1) := superpose eq7201 eq7529 -- forward demodulation 7529,7201
  have eq7669 (X0 X1 X2 : G) : (X2 ◇ X2) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) := superpose eq7201 eq7627 -- forward demodulation 7627,7201
  have eq7679 (X0 X1 X2 : G) : (X2 ◇ X2) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X2)) := superpose eq7658 eq7669 -- forward demodulation 7669,7658
  have eq7684 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq7658 eq7679 -- forward demodulation 7679,7658
  have eq7687 (X1 X2 : G) : (X1 ◇ X1) = (X2 ◇ X2) := superpose eq7658 eq7684 -- forward demodulation 7684,7658
  have eq7955 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1))) = X2 := superpose eq7658 eq295 -- superposition 295,7658
  have eq7968 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X1)) ◇ (X1 ◇ X1)) = X1 := superpose eq7658 eq12 -- superposition 12,7658
  have eq8011 (X0 X1 : G) : ((X1 ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) = X1 := superpose eq7658 eq960 -- superposition 960,7658
  have eq8095 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X1)) = X1 := superpose eq7658 eq7968 -- forward demodulation 7968,7658
  have eq8102 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (X2 ◇ X2)) = X2 := superpose eq7201 eq7955 -- forward demodulation 7955,7201
  have eq8127 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)) = X1 := superpose eq7660 eq8095 -- forward demodulation 8095,7660
  have eq8130 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) = X2 := superpose eq7658 eq8102 -- forward demodulation 8102,7658
  have eq8138 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq269 eq8130 -- forward demodulation 8130,269
  have eq8621 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq7687 eq7 -- superposition 7,7687
  have eq8647 (X0 X1 X2 : G) : ((X1 ◇ (X2 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X2)) = X1 := superpose eq7687 eq960 -- superposition 960,7687
  have eq8690 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = X1 := superpose eq7658 eq8647 -- forward demodulation 8647,7658
  have eq10303 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq7660 eq8621 -- superposition 8621,7660
  have eq11036 (X0 X1 X2 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X1 := superpose eq8138 eq8011 -- superposition 8011,8138
  have eq11255 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)) = (X0 ◇ ((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X3))) := superpose eq6 eq8690 -- superposition 8690,6
  have eq11258 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X0)) = (X0 ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq290 eq8690 -- superposition 8690,290
  have eq11478 (X0 X1 : G) : (X0 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X0)) := superpose eq8138 eq11258 -- forward demodulation 11258,8138
  have eq11481 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)) = (X0 ◇ X3) := superpose eq8138 eq11255 -- forward demodulation 11255,8138
  have eq12885 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X1))) := superpose eq11036 eq11478 -- superposition 11478,11036
  have eq16578 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq11481 eq11481 -- superposition 11481,11481
  have eq17104 (X0 : G) : sK0 ≠ (sK1 ◇ (((sK0 ◇ sK0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq16578 eq10303 -- superposition 10303,16578
  have eq17236 : sK0 ≠ ((sK1 ◇ sK1) ◇ ((sK0 ◇ sK0) ◇ sK0)) := superpose eq12885 eq17104 -- forward demodulation 17104,12885
  subsumption eq17236 eq8127

theorem Equation42323216_implies_Equation113072228 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation113072228 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation113072290_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation113072290 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)) ◇ ((X2 ◇ X2) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ X4) = ((((X1 ◇ X1) ◇ X0) ◇ (X5 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)))) ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3))) ◇ X5)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4)) ◇ X0) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (((X5 ◇ X5) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq10 eq10 -- superposition 10,10
  have eq12 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X2 ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) := superpose eq10 eq6 -- superposition 6,10
  have eq14 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X3)) ◇ X0) ◇ ((((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) ◇ X0)) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq15 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ X0) ◇ (X3 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X3)) := superpose eq10 eq6 -- superposition 6,10
  have eq16 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ X2) = ((((X1 ◇ X1) ◇ X0) ◇ X3) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X0))) ◇ (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X3)) ◇ ((X2 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq6 eq9 -- superposition 9,6
  have eq17 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X4) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X5 ◇ X5) ◇ (X0 ◇ X4)) ◇ (X1 ◇ X0)))) := superpose eq10 eq9 -- superposition 9,10
  have eq20 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (((X3 ◇ X3) ◇ (X1 ◇ X2)) ◇ ((X1 ◇ X1) ◇ X1)))) := superpose eq10 eq9 -- superposition 9,10
  have eq27 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3)) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (((X5 ◇ X5) ◇ X0) ◇ (X2 ◇ X0)))) = X3 := superpose eq10 eq9 -- superposition 9,10
  have eq41 (X0 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq11 eq6 -- superposition 6,11
  have eq61 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ X1) = ((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0))) ◇ (X4 ◇ (((X5 ◇ X5) ◇ X0) ◇ (X1 ◇ X0)))) ◇ (((((X5 ◇ X5) ◇ X0) ◇ (X1 ◇ X0)) ◇ (((X5 ◇ X5) ◇ X0) ◇ (X1 ◇ X0))) ◇ X4)) := superpose eq10 eq8 -- superposition 8,10
  have eq72 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = ((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (((((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3)) := superpose eq11 eq8 -- superposition 8,11
  have eq86 (X0 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq8 eq72 -- forward demodulation 72,8
  have eq88 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq11 eq86 -- forward demodulation 86,11
  have eq95 (X0 X1 X2 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ X1) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X0)))) := superpose eq41 eq9 -- superposition 9,41
  have eq112 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq20 eq95 -- forward demodulation 95,20
  have eq137 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) = ((((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X5 ◇ X5))) := superpose eq15 eq15 -- superposition 15,15
  have eq162 (X0 X1 X2 : G) : (X1 ◇ X1) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq15 eq41 -- superposition 41,15
  have eq169 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) := superpose eq15 eq41 -- superposition 41,15
  have eq172 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) := superpose eq15 eq6 -- superposition 6,15
  have eq199 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1))) := superpose eq112 eq172 -- forward demodulation 172,112
  have eq202 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq112 eq169 -- forward demodulation 169,112
  have eq209 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq88 eq162 -- forward demodulation 162,88
  have eq216 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X1 ◇ X1)) = ((((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((X1 ◇ X1) ◇ (X5 ◇ X5))) := superpose eq112 eq137 -- forward demodulation 137,112
  have eq228 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq112 eq209 -- forward demodulation 209,112
  have eq234 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X1 ◇ X1)) = ((((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X5 ◇ X5)) := superpose eq202 eq216 -- forward demodulation 216,202
  have eq247 (X0 X1 X2 X3 X5 : G) : ((X3 ◇ X3) ◇ (X1 ◇ X1)) = (((X1 ◇ X1) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X5 ◇ X5)) := superpose eq202 eq234 -- forward demodulation 234,202
  have eq254 (X1 X3 X5 : G) : ((X3 ◇ X3) ◇ (X1 ◇ X1)) = ((X1 ◇ X1) ◇ (X5 ◇ X5)) := superpose eq228 eq247 -- forward demodulation 247,228
  have eq257 (X1 X5 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X5 ◇ X5)) := superpose eq202 eq254 -- forward demodulation 254,202
  have eq269 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X2) = ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X3) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X0)))) := superpose eq257 eq9 -- superposition 9,257
  have eq271 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X1) = (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X3 ◇ X3) ◇ (X0 ◇ (X2 ◇ X2))) ◇ (X1 ◇ X0)))) := superpose eq257 eq9 -- superposition 9,257
  have eq274 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X2)) = X1 := superpose eq257 eq6 -- superposition 6,257
  have eq276 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq257 eq10 -- superposition 10,257
  have eq280 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X0)) = ((((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq257 eq15 -- superposition 15,257
  have eq283 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X3)) ◇ X4) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X5 ◇ X5) ◇ (X0 ◇ X4)) ◇ ((X2 ◇ X2) ◇ X0)))) = X3 := superpose eq257 eq9 -- superposition 9,257
  have eq301 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0))) = X3 := superpose eq257 eq6 -- superposition 6,257
  have eq312 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X3 := superpose eq202 eq301 -- forward demodulation 301,202
  have eq315 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X3)) ◇ X4) ◇ ((X0 ◇ X0) ◇ (((X5 ◇ X5) ◇ (X0 ◇ X4)) ◇ ((X2 ◇ X2) ◇ X0)))) = X3 := superpose eq112 eq283 -- forward demodulation 283,112
  have eq317 (X0 X2 X3 : G) : (X0 ◇ X0) = ((((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq202 eq280 -- forward demodulation 280,202
  have eq318 (X0 X1 X3 : G) : ((X0 ◇ X0) ◇ X1) = (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X1 ◇ X0)))) := superpose eq276 eq271 -- forward demodulation 271,276
  have eq320 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X2) = ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X3) ◇ ((X0 ◇ X0) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X0)))) := superpose eq199 eq269 -- forward demodulation 269,199
  have eq330 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq276 eq312 -- forward demodulation 312,276
  have eq333 (X0 X2 X3 : G) : (X0 ◇ X0) = (((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)) := superpose eq276 eq317 -- forward demodulation 317,276
  have eq334 (X0 X1 X3 : G) : ((X0 ◇ X0) ◇ X1) = ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X1 ◇ X0)))) := superpose eq112 eq318 -- forward demodulation 318,112
  have eq335 (X0 X2 : G) : (X2 ◇ X2) = (X0 ◇ X0) := superpose eq315 eq320 -- forward demodulation 320,315
  have eq342 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) = X3 := superpose eq276 eq330 -- forward demodulation 330,276
  have eq344 (X0 X1 X3 : G) : ((X0 ◇ X0) ◇ X1) = ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X1 ◇ X0)))) := superpose eq333 eq334 -- forward demodulation 334,333
  have eq348 (X0 X1 X3 : G) : ((X0 ◇ X0) ◇ X1) = (((X3 ◇ X3) ◇ X0) ◇ (X1 ◇ X0)) := superpose eq342 eq344 -- forward demodulation 344,342
  have eq391 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ X1) = (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X4 ◇ X4) ◇ (X0 ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ (X1 ◇ X0)))) := superpose eq12 eq9 -- superposition 9,12
  have eq406 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X4)) ◇ (X5 ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1)) ◇ X5)) = X4 := superpose eq12 eq6 -- superposition 6,12
  have eq484 (X0 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X4)) ◇ (X5 ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ X5)) = X4 := superpose eq274 eq406 -- forward demodulation 406,274
  have eq498 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ X1) = (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X1 ◇ X0)))) := superpose eq276 eq391 -- forward demodulation 391,276
  have eq555 (X0 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X4)) ◇ X5) ◇ ((X2 ◇ X2) ◇ X5)) = X4 := superpose eq276 eq484 -- forward demodulation 484,276
  have eq562 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X1) = (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq348 eq498 -- forward demodulation 498,348
  have eq604 (X2 X4 X5 : G) : ((X4 ◇ X5) ◇ ((X2 ◇ X2) ◇ X5)) = X4 := superpose eq342 eq555 -- forward demodulation 555,342
  have eq609 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X1) = (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (X2 ◇ (X3 ◇ X3))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2)) ◇ X1) := superpose eq342 eq562 -- forward demodulation 562,342
  have eq641 (X0 X1 X3 : G) : ((X0 ◇ X0) ◇ X1) = ((X3 ◇ X3) ◇ X1) := superpose eq274 eq609 -- forward demodulation 609,274
  have eq1052 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq335 eq7 -- superposition 7,335
  have eq1520 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)) = (X0 ◇ ((X4 ◇ X4) ◇ ((X2 ◇ X2) ◇ X3))) := superpose eq6 eq604 -- superposition 604,6
  have eq1700 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)) = (X0 ◇ X3) := superpose eq342 eq1520 -- forward demodulation 1520,342
  have eq2387 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq641 eq1052 -- superposition 1052,641
  have eq4926 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ (X1 ◇ X0))) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X5 ◇ X5) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3)) ◇ (((X6 ◇ X6) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (X3 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))))) := superpose eq9 eq27 -- superposition 27,9
  have eq4928 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0)) ◇ (((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0))) ◇ X4) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X6 ◇ X6) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X4 ◇ (((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0)))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X4 ◇ (((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0))))) ◇ (((X7 ◇ X7) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ (((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0))) ◇ (X3 ◇ X3))))) := superpose eq8 eq27 -- superposition 27,8
  have eq5135 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ ((X4 ◇ X4) ◇ (X2 ◇ X2))) = (X0 ◇ ((X6 ◇ X6) ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (((X5 ◇ X5) ◇ X2) ◇ (X3 ◇ X2))))) := superpose eq27 eq604 -- superposition 604,27
  have eq5136 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ ((X4 ◇ X4) ◇ (X2 ◇ X2))) = (X0 ◇ (((X5 ◇ X5) ◇ X2) ◇ (X3 ◇ X2))) := superpose eq342 eq5135 -- forward demodulation 5135,342
  have eq5318 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0)) ◇ (((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0))) ◇ X4) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X6 ◇ X6) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) ◇ (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X4 ◇ (((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0)))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X4 ◇ (((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0))))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X4 ◇ (((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0)))))) := superpose eq348 eq4928 -- forward demodulation 4928,348
  have eq5320 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ (X1 ◇ X0))) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X5 ◇ X5) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3))) := superpose eq348 eq4926 -- forward demodulation 4926,348
  have eq5329 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((X2 ◇ X2) ◇ X3)) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ ((X4 ◇ X4) ◇ (X2 ◇ X2))) := superpose eq348 eq5136 -- forward demodulation 5136,348
  have eq5501 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0)) ◇ (((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0))) ◇ X4) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X6 ◇ X6) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) ◇ (X4 ◇ (((X5 ◇ X5) ◇ (X0 ◇ (X3 ◇ X3))) ◇ (X1 ◇ X0)))) := superpose eq342 eq5318 -- forward demodulation 5318,342
  have eq5503 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ (X1 ◇ X0))) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X5 ◇ X5) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ X3) := superpose eq342 eq5320 -- forward demodulation 5320,342
  have eq5512 (X0 X1 X2 X3 : G) : (X0 ◇ ((X2 ◇ X2) ◇ X3)) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ (X2 ◇ X2)) := superpose eq202 eq5329 -- forward demodulation 5329,202
  have eq5672 (X0 X1 X2 X3 X4 X6 : G) : ((((X3 ◇ X3) ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X6 ◇ X6) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3)))) ◇ (X4 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq1700 eq5501 -- forward demodulation 5501,1700
  have eq5674 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ (X1 ◇ X0))) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3) := superpose eq342 eq5503 -- forward demodulation 5503,342
  have eq5683 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) = (X0 ◇ ((X2 ◇ X2) ◇ X3)) := superpose eq276 eq5512 -- forward demodulation 5512,276
  have eq5812 (X0 X1 X2 X3 X4 : G) : ((((X3 ◇ X3) ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X3 ◇ X3)) ◇ (X4 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq342 eq5672 -- forward demodulation 5672,342
  have eq5814 (X0 X1 X3 X4 : G) : ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ (X1 ◇ X0))) = (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X3) := superpose eq348 eq5674 -- forward demodulation 5674,348
  have eq5902 (X0 X1 X2 X3 X4 : G) : ((((X3 ◇ X3) ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X4 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq276 eq5812 -- forward demodulation 5812,276
  have eq5904 (X0 X1 X3 X4 : G) : ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X3)) ◇ (X1 ◇ X0))) = (X1 ◇ X3) := superpose eq342 eq5814 -- forward demodulation 5814,342
  have eq5960 (X1 X3 X4 : G) : ((((X3 ◇ X3) ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4) = (X1 ◇ (X4 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq342 eq5902 -- forward demodulation 5902,342
  have eq5962 (X0 X1 X3 X4 : G) : (X1 ◇ X3) = ((X1 ◇ X0) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X3))) := superpose eq5683 eq5904 -- forward demodulation 5904,5683
  have eq5993 (X1 X3 X4 : G) : ((X1 ◇ X1) ◇ X4) = (X1 ◇ (X4 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq333 eq5960 -- forward demodulation 5960,333
  have eq6751 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X3 ◇ X3) ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X5)) ◇ (X2 ◇ X1))) ◇ X6)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)))) ◇ ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X5)) ◇ (X2 ◇ X1))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X5)) ◇ (X2 ◇ X1)))) ◇ (((X7 ◇ X7) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X5))) = X6 := superpose eq17 eq6 -- superposition 6,17
  have eq6774 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X3 ◇ X3) ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X5)) ◇ (X2 ◇ X1))) ◇ X6)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)))) ◇ (X5 ◇ ((X7 ◇ X7) ◇ ((X1 ◇ X1) ◇ X2)))) = X6 := superpose eq5683 eq6751 -- forward demodulation 6751,5683
  have eq7091 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X3 ◇ X3) ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X5)) ◇ (X2 ◇ X1))) ◇ X6)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)))) ◇ (X5 ◇ X2)) = X6 := superpose eq342 eq6774 -- forward demodulation 6774,342
  have eq7389 (X1 X2 X3 X4 X5 X6 : G) : ((((X3 ◇ X3) ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X5)) ◇ (X2 ◇ X1))) ◇ X6)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X5 ◇ X2)) = X6 := superpose eq5683 eq7091 -- forward demodulation 7091,5683
  have eq7682 (X1 X2 X3 X4 X5 X6 : G) : (((X3 ◇ X3) ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X5)) ◇ (X2 ◇ X1))) ◇ X6)) ◇ (X5 ◇ X2)) = X6 := superpose eq276 eq7389 -- forward demodulation 7389,276
  have eq7933 (X1 X2 X4 X5 X6 : G) : ((X6 ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X5)) ◇ (X2 ◇ X1)))) ◇ (X5 ◇ X2)) = X6 := superpose eq5683 eq7682 -- forward demodulation 7682,5683
  have eq8126 (X1 X2 X4 X5 X6 : G) : ((X6 ◇ ((X2 ◇ X1) ◇ ((X4 ◇ X4) ◇ (X1 ◇ X5)))) ◇ (X5 ◇ X2)) = X6 := superpose eq5683 eq7933 -- forward demodulation 7933,5683
  have eq8262 (X2 X5 X6 : G) : ((X6 ◇ (X2 ◇ X5)) ◇ (X5 ◇ X2)) = X6 := superpose eq5962 eq8126 -- forward demodulation 8126,5962
  have eq8604 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ X2)) = (X0 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X1))) := superpose eq8262 eq604 -- superposition 604,8262
  have eq9076 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ X2) = ((((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0)))) ◇ (X5 ◇ ((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X0))))) ◇ ((((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X0))) ◇ ((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X0)))) ◇ X5)) := superpose eq8262 eq61 -- superposition 61,8262
  have eq9440 (X0 X1 X2 X5 : G) : (((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ X2) = ((((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ (X5 ◇ ((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X0))))) ◇ ((((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X0))) ◇ ((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X0)))) ◇ X5)) := superpose eq342 eq9076 -- forward demodulation 9076,342
  have eq9699 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X0))) = (((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ X2) := superpose eq274 eq9440 -- forward demodulation 9440,274
  have eq13121 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2)) ◇ (((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X0)) ◇ X2)) = ((((X4 ◇ X4) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2)) ◇ X5) ◇ (((((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2)) ◇ (((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2))) ◇ X0) ◇ (((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2)) ◇ (((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2))) ◇ X0)) ◇ (((X6 ◇ X6) ◇ ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2)) ◇ X5)) ◇ (X0 ◇ (((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2)))))) := superpose eq14 eq16 -- superposition 16,14
  have eq13359 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2)) ◇ (((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X0)) ◇ X2)) = ((((X4 ◇ X4) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2)) ◇ X5) ◇ ((X0 ◇ (((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2))) ◇ ((X6 ◇ X6) ◇ ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2)) ◇ X5)))) := superpose eq8604 eq13121 -- forward demodulation 13121,8604
  have eq13643 (X0 X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2)) ◇ (((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X0)) ◇ X2)) = ((((X4 ◇ X4) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2)) ◇ X5) ◇ (X0 ◇ X5)) := superpose eq5962 eq13359 -- forward demodulation 13359,5962
  have eq13903 (X0 X1 X2 X3 X5 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2)) ◇ (((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X0)) ◇ X2)) = ((X2 ◇ X5) ◇ (X0 ◇ X5)) := superpose eq342 eq13643 -- forward demodulation 13643,342
  have eq14110 (X0 X1 X2 X3 X5 : G) : ((X2 ◇ X5) ◇ (X0 ◇ X5)) = ((X2 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2)))) ◇ ((((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X0)) ◇ X2) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X2))) := superpose eq9699 eq13903 -- forward demodulation 13903,9699
  have eq14253 (X0 X1 X2 X5 : G) : ((X2 ◇ X5) ◇ (X0 ◇ X5)) = ((X2 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2)))) ◇ X0) := superpose eq14 eq14110 -- forward demodulation 14110,14
  have eq14369 (X0 X2 X5 : G) : (X2 ◇ X0) = ((X2 ◇ X5) ◇ (X0 ◇ X5)) := superpose eq276 eq14253 -- forward demodulation 14253,276
  have eq14716 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq14369 eq2387 -- superposition 2387,14369
  have eq14970 (X0 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq5993 eq14716 -- forward demodulation 14716,5993
  subsumption eq14970 eq342

theorem Equation42323216_implies_Equation113072290 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation113072290 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation113072321_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation113072321 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X4 ◇ X4) ◇ X4) = ((((X1 ◇ X1) ◇ X0) ◇ (X5 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)))) ◇ ((X5 ◇ X5) ◇ X5)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)) ◇ X0) ◇ (((((X4 ◇ X4) ◇ (X5 ◇ X0)) ◇ (X2 ◇ X5)) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X0)) ◇ (X2 ◇ X5))) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X0)) ◇ (X2 ◇ X5)))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 : G) : (X0 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq13 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) = X2 := superpose eq10 eq6 -- superposition 6,10
  have eq14 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) = X2 := superpose eq10 eq6 -- superposition 6,10
  have eq17 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X2)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq21 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) = X3 := superpose eq10 eq17 -- forward demodulation 17,10
  have eq23 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq10 eq13 -- forward demodulation 13,10
  have eq25 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X2)) = X3 := superpose eq10 eq21 -- forward demodulation 21,10
  have eq37 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ X1) = ((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3))) ◇ (X4 ◇ (((X5 ◇ X5) ◇ X0) ◇ (X1 ◇ X0)))) ◇ ((X4 ◇ X4) ◇ X4)) := superpose eq10 eq8 -- superposition 8,10
  have eq80 (X0 X1 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ X1) = (((X3 ◇ X3) ◇ (X4 ◇ (((X5 ◇ X5) ◇ X0) ◇ (X1 ◇ X0)))) ◇ ((X4 ◇ X4) ◇ X4)) := superpose eq23 eq37 -- forward demodulation 37,23
  have eq90 (X0 X1 X5 : G) : ((X1 ◇ X1) ◇ X1) = (((X5 ◇ X5) ◇ X0) ◇ (X1 ◇ X0)) := superpose eq14 eq80 -- forward demodulation 80,14
  have eq106 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq23 eq10 -- superposition 10,23
  have eq115 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq23 eq10 -- superposition 10,23
  have eq147 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ X2)) ◇ X3) ◇ (((((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X5)) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X5))) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X3)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ X5)))) = X2 := superpose eq10 eq9 -- superposition 9,10
  have eq179 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ X3)) ◇ (((X4 ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (X0 ◇ X5))) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0))) = X3 := superpose eq8 eq9 -- superposition 9,8
  have eq203 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ X3)) ◇ (((X4 ◇ X4) ◇ (X5 ◇ (X6 ◇ X6))) ◇ (X0 ◇ X5))) ◇ X0) = X3 := superpose eq23 eq179 -- forward demodulation 179,23
  have eq223 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ X2)) ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) = X2 := superpose eq25 eq147 -- forward demodulation 147,25
  have eq229 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ X3)) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X0 ◇ X5))) ◇ X0) = X3 := superpose eq106 eq203 -- forward demodulation 203,106
  have eq238 (X2 X3 : G) : ((X2 ◇ X3) ◇ ((X3 ◇ X3) ◇ X3)) = X2 := superpose eq23 eq223 -- forward demodulation 223,23
  have eq241 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3)) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X0 ◇ X5))) ◇ X0) = X3 := superpose eq106 eq229 -- forward demodulation 229,106
  have eq248 (X0 X3 X4 X5 : G) : ((X3 ◇ (((X4 ◇ X4) ◇ X5) ◇ (X0 ◇ X5))) ◇ X0) = X3 := superpose eq23 eq241 -- forward demodulation 241,23
  have eq442 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq115 eq7 -- superposition 7,115
  have eq456 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = X1 := superpose eq115 eq238 -- superposition 238,115
  have eq586 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ ((((X3 ◇ X3) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) ◇ ((X3 ◇ X3) ◇ X2))) := superpose eq14 eq238 -- superposition 238,14
  have eq587 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ X2) := superpose eq23 eq586 -- forward demodulation 586,23
  have eq664 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X1) = (X0 ◇ (X1 ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq23 eq90 -- superposition 90,23
  have eq673 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2))) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2))) = (((X4 ◇ X4) ◇ ((X3 ◇ X3) ◇ X3)) ◇ X0) := superpose eq6 eq90 -- superposition 90,6
  have eq844 (X0 X1 X2 X3 : G) : (X3 ◇ X0) = (((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2))) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2))) := superpose eq23 eq673 -- forward demodulation 673,23
  have eq896 (X0 X1 X2 X3 : G) : (X3 ◇ X0) = ((X3 ◇ X2) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X0))) := superpose eq587 eq844 -- forward demodulation 844,587
  have eq916 (X0 X2 X3 : G) : (X3 ◇ X0) = ((X3 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq587 eq896 -- forward demodulation 896,587
  have eq1382 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ sK2) ◇ ((((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1))) ◇ sK1) ◇ sK2))) := superpose eq248 eq442 -- superposition 442,248
  have eq1409 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1))) ◇ sK1))) := superpose eq916 eq1382 -- forward demodulation 1382,916
  have eq1481 (X0 X1 : G) : sK0 ≠ (((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1))) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1))) := superpose eq664 eq1409 -- forward demodulation 1409,664
  have eq1515 (X0 X1 : G) : sK0 ≠ ((sK0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq587 eq1481 -- forward demodulation 1481,587
  subsumption eq1515 eq456

theorem Equation42323216_implies_Equation113072321 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation113072321 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation113072356_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation113072356 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)) ◇ ((X4 ◇ X4) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X5 ◇ X5) ◇ X4) = ((((X1 ◇ X1) ◇ X0) ◇ (X6 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)))) ◇ ((X7 ◇ X7) ◇ X6)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4)) ◇ X0) ◇ ((X7 ◇ X7) ◇ (((X5 ◇ X5) ◇ (X6 ◇ X0)) ◇ (X3 ◇ X6)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X2 X3 : G) : (X0 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq13 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq10 eq10 -- superposition 10,10
  have eq15 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X4 ◇ X4) ◇ (X3 ◇ X3))) = X2 := superpose eq10 eq6 -- superposition 6,10
  have eq16 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) = X2 := superpose eq10 eq6 -- superposition 6,10
  have eq20 (X0 X1 X2 X3 X4 X5 : G) : (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2)) ◇ ((X5 ◇ X5) ◇ X4)) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq23 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq10 eq15 -- forward demodulation 15,10
  have eq72 (X0 X1 X2 X4 X5 X6 X7 : G) : (((X4 ◇ X4) ◇ (X5 ◇ (X2 ◇ X2))) ◇ (X1 ◇ X5)) = (((X0 ◇ X0) ◇ X1) ◇ ((X7 ◇ X7) ◇ (X6 ◇ X6))) := superpose eq8 eq6 -- superposition 6,8
  have eq77 (X0 X1 X2 X4 X5 : G) : ((X0 ◇ X0) ◇ X1) = (((X4 ◇ X4) ◇ (X5 ◇ (X2 ◇ X2))) ◇ (X1 ◇ X5)) := superpose eq10 eq72 -- forward demodulation 72,10
  have eq108 (X0 X1 X4 X5 : G) : ((X0 ◇ X0) ◇ X1) = (((X4 ◇ X4) ◇ X5) ◇ (X1 ◇ X5)) := superpose eq13 eq77 -- forward demodulation 77,13
  have eq150 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X0) ◇ ((X4 ◇ X4) ◇ X0)) = X3 := superpose eq13 eq6 -- superposition 6,13
  have eq152 (X0 X3 X4 : G) : ((X3 ◇ X0) ◇ ((X4 ◇ X4) ◇ X0)) = X3 := superpose eq23 eq150 -- forward demodulation 150,23
  have eq180 (X0 X1 X2 X3 X4 X5 X6 : G) : (X2 ◇ X2) = (((X0 ◇ X0) ◇ X3) ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ (X6 ◇ X3)) ◇ ((X1 ◇ X1) ◇ X6)))) := superpose eq10 eq9 -- superposition 9,10
  have eq212 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X5)) ◇ (((X6 ◇ X6) ◇ (X7 ◇ (X8 ◇ X8))) ◇ (X1 ◇ X7))) ◇ ((X9 ◇ X9) ◇ ((X0 ◇ X0) ◇ X1))) = X5 := superpose eq8 eq9 -- superposition 9,8
  have eq217 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4)) ◇ X3) ◇ (X0 ◇ X0)) = X4 := superpose eq10 eq9 -- superposition 9,10
  have eq222 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X5 ◇ X5) ◇ (X6 ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)))) ◇ (X3 ◇ X6)) = ((X0 ◇ (X7 ◇ (X4 ◇ X4))) ◇ ((X8 ◇ X8) ◇ X7)) := superpose eq9 eq6 -- superposition 6,9
  have eq234 (X0 X1 X2 X3 X5 X6 X7 X8 : G) : (((X5 ◇ X5) ◇ (X6 ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)))) ◇ (X3 ◇ X6)) = ((X0 ◇ X7) ◇ ((X8 ◇ X8) ◇ X7)) := superpose eq13 eq222 -- forward demodulation 222,13
  have eq237 (X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X4)) ◇ X3) = X4 := superpose eq13 eq217 -- forward demodulation 217,13
  have eq241 (X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X5)) ◇ (((X6 ◇ X6) ◇ (X7 ◇ (X8 ◇ X8))) ◇ (X1 ◇ X7))) ◇ X1) = X5 := superpose eq23 eq212 -- forward demodulation 212,23
  have eq260 (X0 X2 X3 X4 : G) : (X2 ◇ X2) = (((X0 ◇ X0) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) := superpose eq16 eq180 -- forward demodulation 180,16
  have eq273 (X0 X1 X2 X3 X5 X6 : G) : (((X5 ◇ X5) ◇ (X6 ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)))) ◇ (X3 ◇ X6)) = X0 := superpose eq152 eq234 -- forward demodulation 234,152
  have eq274 (X1 X2 X3 X4 X5 X6 X7 : G) : ((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ X5)) ◇ (((X6 ◇ X6) ◇ X7) ◇ (X1 ◇ X7))) ◇ X1) = X5 := superpose eq13 eq241 -- forward demodulation 241,13
  have eq278 (X0 X2 : G) : (X0 ◇ X0) = (X2 ◇ X2) := superpose eq152 eq260 -- forward demodulation 260,152
  have eq284 (X1 X2 X3 X5 X6 X7 : G) : ((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X5)) ◇ (((X6 ◇ X6) ◇ X7) ◇ (X1 ◇ X7))) ◇ X1) = X5 := superpose eq13 eq274 -- forward demodulation 274,13
  have eq288 (X1 X5 X6 X7 : G) : ((X5 ◇ (((X6 ◇ X6) ◇ X7) ◇ (X1 ◇ X7))) ◇ X1) = X5 := superpose eq23 eq284 -- forward demodulation 284,23
  have eq346 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq278 eq7 -- superposition 7,278
  have eq1107 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1))) = X2 := superpose eq108 eq23 -- superposition 23,108
  have eq1122 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq108 eq346 -- superposition 346,108
  have eq1397 (X0 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (sK0 ◇ ((X2 ◇ X2) ◇ X0))) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq23 eq1122 -- superposition 1122,23
  have eq1723 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)))) ◇ X0)) ◇ (((X8 ◇ X8) ◇ (((X9 ◇ X9) ◇ X7) ◇ X0)) ◇ X6)) = X1 := superpose eq9 eq288 -- superposition 288,9
  have eq1753 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ X5) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X4))) ◇ X0)) := superpose eq237 eq288 -- superposition 288,237
  have eq1769 (X0 X2 X3 X4 X5 X6 : G) : (X3 ◇ X2) = ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ (X6 ◇ X3)) ◇ (X2 ◇ X6)))) := superpose eq288 eq9 -- superposition 9,288
  have eq1833 (X2 X3 X5 X6 : G) : (X3 ◇ X2) = (((X5 ◇ X5) ◇ (X6 ◇ X3)) ◇ (X2 ◇ X6)) := superpose eq23 eq1769 -- forward demodulation 1769,23
  have eq1841 (X0 X1 X5 : G) : (X0 ◇ X5) = ((X1 ◇ X1) ◇ (X5 ◇ X0)) := superpose eq1107 eq1753 -- forward demodulation 1753,1107
  have eq1862 (X0 X1 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ ((((X4 ◇ X4) ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)) ◇ X0)) ◇ (((X8 ◇ X8) ◇ (((X9 ◇ X9) ◇ X7) ◇ X0)) ◇ X6)) = X1 := superpose eq23 eq1723 -- forward demodulation 1723,23
  have eq1890 (X0 X1 X4 X5 X6 X7 X9 : G) : ((X1 ◇ ((((X4 ◇ X4) ◇ (X5 ◇ X6)) ◇ (X7 ◇ X5)) ◇ X0)) ◇ ((X0 ◇ ((X9 ◇ X9) ◇ X7)) ◇ X6)) = X1 := superpose eq1841 eq1862 -- forward demodulation 1862,1841
  have eq1898 (X0 X1 X6 X7 X9 : G) : ((X1 ◇ ((X6 ◇ X7) ◇ X0)) ◇ ((X0 ◇ ((X9 ◇ X9) ◇ X7)) ◇ X6)) = X1 := superpose eq1833 eq1890 -- forward demodulation 1890,1833
  have eq1916 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ (sK0 ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1)))) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq288 eq1397 -- superposition 1397,288
  have eq8171 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ (X4 ◇ X0)) ◇ (X5 ◇ X4))) = (((X6 ◇ X6) ◇ ((X7 ◇ X7) ◇ X5)) ◇ X0) := superpose eq20 eq108 -- superposition 108,20
  have eq8196 (X0 X1 X2 X3 X4 X5 : G) : (X5 ◇ X0) = ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ (X4 ◇ X0)) ◇ (X5 ◇ X4))) := superpose eq23 eq8171 -- forward demodulation 8171,23
  have eq8386 (X0 X2 X3 X4 X5 : G) : (X5 ◇ X0) = ((X5 ◇ X4) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ (X4 ◇ X0))) := superpose eq1841 eq8196 -- forward demodulation 8196,1841
  have eq8507 (X0 X3 X4 X5 : G) : (X5 ◇ X0) = ((X5 ◇ X4) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X0))) := superpose eq1841 eq8386 -- forward demodulation 8386,1841
  have eq8567 (X0 X4 X5 : G) : (X5 ◇ X0) = ((X5 ◇ X4) ◇ (X0 ◇ X4)) := superpose eq1841 eq8507 -- forward demodulation 8507,1841
  have eq15801 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X0))))) = (((X7 ◇ X7) ◇ (X6 ◇ X3)) ◇ X0) := superpose eq273 eq108 -- superposition 108,273
  have eq15810 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ X0)))) ◇ (sK0 ◇ (((X6 ◇ X6) ◇ (X5 ◇ X2)) ◇ X0))) ◇ sK2) ◇ (((X7 ◇ X7) ◇ sK1) ◇ sK2))) := superpose eq273 eq1916 -- superposition 1916,273
  have eq15823 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ X0)))) ◇ (sK0 ◇ (((X6 ◇ X6) ◇ (X5 ◇ X2)) ◇ X0))) ◇ ((X7 ◇ X7) ◇ sK1))) := superpose eq8567 eq15810 -- forward demodulation 15810,8567
  have eq15832 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X0))))) = ((X3 ◇ X6) ◇ X0) := superpose eq1841 eq15801 -- forward demodulation 15801,1841
  have eq16181 (X0 X1 X2 X3 X4 X5 X7 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ X0)))) ◇ (sK0 ◇ ((X2 ◇ X5) ◇ X0))) ◇ ((X7 ◇ X7) ◇ sK1))) := superpose eq1841 eq15823 -- forward demodulation 15823,1841
  have eq16190 (X0 X3 X4 X5 X6 : G) : (X3 ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ X0))) = ((X3 ◇ X6) ◇ X0) := superpose eq23 eq15832 -- forward demodulation 15832,23
  have eq16429 (X0 X2 X3 X4 X5 X7 : G) : sK0 ≠ (sK1 ◇ (((((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ X0)) ◇ X2) ◇ (sK0 ◇ ((X2 ◇ X5) ◇ X0))) ◇ ((X7 ◇ X7) ◇ sK1))) := superpose eq1841 eq16181 -- forward demodulation 16181,1841
  have eq16438 (X0 X3 X5 X6 : G) : ((X3 ◇ X6) ◇ X0) = (X3 ◇ (X0 ◇ ((X5 ◇ X5) ◇ X6))) := superpose eq1841 eq16190 -- forward demodulation 16190,1841
  have eq16563 (X0 X2 X4 X5 X7 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ ((X4 ◇ X4) ◇ X5)) ◇ X2) ◇ (sK0 ◇ ((X2 ◇ X5) ◇ X0))) ◇ ((X7 ◇ X7) ◇ sK1))) := superpose eq1841 eq16429 -- forward demodulation 16429,1841
  have eq16613 (X0 X2 X4 X5 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ ((X4 ◇ X4) ◇ X5)) ◇ X2) ◇ (sK0 ◇ ((X2 ◇ X5) ◇ X0)))) := superpose eq16438 eq16563 -- forward demodulation 16563,16438
  have eq16633 (X0 X2 X4 X5 : G) : sK0 ≠ ((sK0 ◇ ((X2 ◇ X5) ◇ X0)) ◇ ((X0 ◇ ((X4 ◇ X4) ◇ X5)) ◇ X2)) := superpose eq1841 eq16613 -- forward demodulation 16613,1841
  subsumption eq16633 eq1898

theorem Equation42323216_implies_Equation113072356 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation113072356 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation121882187_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation121882187 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X3)))) ◇ (X3 ◇ X1)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))))) = (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X4)))) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X4))))) ◇ X0) ◇ (X2 ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ ((X3 ◇ X3) ◇ X4)))))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ ((X1 ◇ X2) ◇ (X3 ◇ ((X4 ◇ X4) ◇ ((X2 ◇ X2) ◇ (X2 ◇ (X0 ◇ ((X5 ◇ X5) ◇ X1)))))))) ◇ X0) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq50 (X0 X1 X2 X4 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) ◇ ((X4 ◇ X4) ◇ X2)) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq90 (X0 X1 X2 X3 X5 : G) : (((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) ◇ ((X5 ◇ X5) ◇ X0)) = X1 := superpose eq9 eq50 -- superposition 50,9
  have eq100 (X0 X1 X2 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) = X0 := superpose eq50 eq6 -- superposition 6,50
  have eq101 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) = X0 := superpose eq50 eq9 -- superposition 9,50
  have eq116 (X0 X1 X5 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X5 ◇ X5) ◇ X0)) = X1 := superpose eq100 eq90 -- forward demodulation 90,100
  have eq152 (X0 X1 X2 X3 X4 : G) : (((((X2 ◇ X2) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X0))))) ◇ (X4 ◇ X4)) = X3 := superpose eq9 eq11 -- superposition 11,9
  have eq182 (X1 X2 X3 X4 : G) : (((((X2 ◇ X2) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X3 ◇ X1))) ◇ (X4 ◇ X4)) = X3 := superpose eq116 eq152 -- forward demodulation 152,116
  have eq206 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq100 eq100 -- superposition 100,100
  have eq214 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ (X1 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))))) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq100 eq9 -- superposition 9,100
  have eq221 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X3 ◇ X3) ◇ (X3 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2)))) ◇ ((X0 ◇ X0) ◇ X3)) := superpose eq100 eq9 -- superposition 9,100
  have eq258 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) = (((((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ X1)) ◇ X0) := superpose eq100 eq9 -- superposition 9,100
  have eq266 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) = ((((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ X1)) ◇ X0) := superpose eq100 eq258 -- forward demodulation 258,100
  have eq279 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ (X2 ◇ X2)) := superpose eq116 eq221 -- forward demodulation 221,116
  have eq283 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq101 eq214 -- forward demodulation 214,101
  have eq296 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) = (((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ X1)) ◇ X0) := superpose eq206 eq266 -- forward demodulation 266,206
  have eq307 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq206 eq279 -- forward demodulation 279,206
  have eq310 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq206 eq283 -- forward demodulation 283,206
  have eq316 (X0 X1 X4 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X1)) = (((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ X1)) ◇ X0) := superpose eq100 eq296 -- forward demodulation 296,100
  have eq319 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq206 eq307 -- forward demodulation 307,206
  have eq321 (X0 X1 : G) : (X1 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X1)) := superpose eq310 eq316 -- forward demodulation 316,310
  have eq343 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((((X4 ◇ X4) ◇ X5) ◇ ((X4 ◇ X4) ◇ X5)) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))))) ◇ ((((X4 ◇ X4) ◇ X5) ◇ ((X4 ◇ X4) ◇ X5)) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3)))))))) ◇ ((X6 ◇ X6) ◇ (X6 ◇ X1))) ◇ (X5 ◇ ((((X4 ◇ X4) ◇ X5) ◇ ((X4 ◇ X4) ◇ X5)) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))))))) = X6 := superpose eq9 eq10 -- superposition 10,9
  have eq346 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X5 ◇ ((X6 ◇ X6) ◇ X0)))) = (((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0))) ◇ ((((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X5 ◇ ((X6 ◇ X6) ◇ X0)))) ◇ ((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X5 ◇ ((X6 ◇ X6) ◇ X0))))) ◇ X5)) ◇ (X2 ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)))) := superpose eq10 eq10 -- superposition 10,10
  have eq359 (X0 X1 X2 : G) : (((((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq100 eq10 -- superposition 10,100
  have eq363 (X0 X1 X2 X3 : G) : (((X3 ◇ X3) ◇ (X3 ◇ ((((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ (X2 ◇ X2)))) ◇ (X1 ◇ X3)) = ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ X0))) := superpose eq10 eq9 -- superposition 9,10
  have eq390 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X1) = (((X3 ◇ X3) ◇ (X3 ◇ ((((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ (X2 ◇ X2)))) ◇ (X1 ◇ X3)) := superpose eq321 eq363 -- forward demodulation 363,321
  have eq394 (X0 X1 X2 : G) : ((((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1))))) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq206 eq359 -- forward demodulation 359,206
  have eq406 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X5 ◇ ((X6 ◇ X6) ◇ X0)))) = ((((X0 ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X5 ◇ ((X6 ◇ X6) ◇ X0)))) ◇ ((((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X5 ◇ ((X6 ◇ X6) ◇ X0))))) ◇ X5)) ◇ (X2 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2)))) := superpose eq321 eq346 -- forward demodulation 346,321
  have eq409 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) ◇ ((X4 ◇ X4) ◇ X5)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) ◇ ((X4 ◇ X4) ◇ X5))) ◇ ((X6 ◇ X6) ◇ (X6 ◇ X1))) ◇ (X5 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) ◇ ((X4 ◇ X4) ◇ X5)))) = X6 := superpose eq321 eq343 -- forward demodulation 343,321
  have eq436 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X1) = ((((((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ (X2 ◇ X2)) ◇ X3) ◇ (X1 ◇ X3)) := superpose eq321 eq390 -- forward demodulation 390,321
  have eq438 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq182 eq394 -- forward demodulation 394,182
  have eq445 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X5 ◇ ((X6 ◇ X6) ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))) = ((((X0 ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((((X5 ◇ ((X6 ◇ X6) ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))) ◇ ((X5 ◇ ((X6 ◇ X6) ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4)))) ◇ X5)) ◇ (X2 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2)))) := superpose eq321 eq406 -- forward demodulation 406,321
  have eq448 (X1 X4 X5 X6 : G) : ((((X1 ◇ ((X4 ◇ X4) ◇ X5)) ◇ (X1 ◇ ((X4 ◇ X4) ◇ X5))) ◇ ((X6 ◇ X6) ◇ (X6 ◇ X1))) ◇ (X5 ◇ (X1 ◇ ((X4 ◇ X4) ◇ X5)))) = X6 := superpose eq101 eq409 -- forward demodulation 409,101
  have eq469 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X1) = (((((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ X3) ◇ (X1 ◇ X3)) := superpose eq206 eq436 -- forward demodulation 436,206
  have eq473 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X5 ◇ ((X6 ◇ X6) ◇ X0)) ◇ ((X3 ◇ X3) ◇ (X4 ◇ X4))) = (X5 ◇ (X2 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2)))) := superpose eq438 eq445 -- forward demodulation 445,438
  have eq475 (X1 X4 X5 X6 : G) : ((X6 ◇ X1) ◇ (X5 ◇ (X1 ◇ ((X4 ◇ X4) ◇ X5)))) = X6 := superpose eq438 eq448 -- forward demodulation 448,438
  have eq489 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X1) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X3) ◇ (X1 ◇ X3)) := superpose eq101 eq469 -- forward demodulation 469,101
  have eq491 (X0 X1 X2 X5 X6 : G) : (X5 ◇ ((X6 ◇ X6) ◇ X0)) = (X5 ◇ (X2 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2)))) := superpose eq100 eq473 -- forward demodulation 473,100
  have eq494 (X0 X1 X3 : G) : ((X0 ◇ X0) ◇ X1) = (((X0 ◇ X0) ◇ X3) ◇ (X1 ◇ X3)) := superpose eq438 eq489 -- forward demodulation 489,438
  have eq718 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X2) = (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ ((X2 ◇ ((X4 ◇ X4) ◇ (X3 ◇ X3))) ◇ X1)) := superpose eq475 eq6 -- superposition 6,475
  have eq741 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)) = (X0 ◇ X2) := superpose eq100 eq718 -- forward demodulation 718,100
  have eq783 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq321 eq741 -- forward demodulation 741,321
  have eq918 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq319 eq7 -- superposition 7,319
  have eq980 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq783 eq918 -- forward demodulation 918,783
  have eq1317 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X1) = (X0 ◇ (X1 ◇ (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X2))))) := superpose eq475 eq494 -- superposition 494,475
  have eq1969 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ (X1 ◇ (sK1 ◇ ((X2 ◇ X2) ◇ X1))))) := superpose eq491 eq980 -- superposition 980,491
  have eq2300 (X0 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq1317 eq1969 -- forward demodulation 1969,1317
  subsumption eq2300 eq438

theorem Equation42323216_implies_Equation121882187 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation121882187 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation121884995_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation121884995 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X0 ◇ X0) ◇ X3)))) ◇ (X3 ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X0) ◇ (X4 ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ ((X0 ◇ X0) ◇ X3)))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X4 ◇ ((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ (X3 ◇ (X0 ◇ ((X0 ◇ X0) ◇ X2)))))))) ◇ X0) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq15 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X2 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2)))) = X1 := superpose eq10 eq6 -- superposition 6,10
  have eq16 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X0 ◇ X0)))) ◇ ((X3 ◇ X3) ◇ X2)) = X0 := superpose eq10 eq6 -- superposition 6,10
  have eq20 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ ((X3 ◇ X3) ◇ X0)))) ◇ X0) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq21 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2)) = X0 := superpose eq10 eq16 -- forward demodulation 16,10
  have eq33 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ ((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X2) ◇ (X0 ◇ (X0 ◇ X0)))))) := superpose eq10 eq9 -- superposition 9,10
  have eq35 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2) ◇ X0)))) := superpose eq10 eq9 -- superposition 9,10
  have eq37 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ X2) ◇ (X3 ◇ ((X3 ◇ X3) ◇ X0))) = (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0))) := superpose eq9 eq9 -- superposition 9,9
  have eq41 (X0 X1 : G) : (X0 ◇ X0) = (X0 ◇ (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq9 eq6 -- superposition 6,9
  have eq48 (X0 X1 : G) : (X0 ◇ X0) = (X0 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0))) := superpose eq10 eq41 -- forward demodulation 41,10
  have eq51 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)))) := superpose eq10 eq35 -- forward demodulation 35,10
  have eq53 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ ((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ X2) ◇ X0)))) := superpose eq10 eq33 -- forward demodulation 33,10
  have eq61 (X0 X1 : G) : (X0 ◇ X0) = (X0 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq10 eq48 -- forward demodulation 48,10
  have eq63 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X2) ◇ X0)))) := superpose eq10 eq53 -- forward demodulation 53,10
  have eq69 (X0 X1 X2 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X2)))) := superpose eq10 eq15 -- superposition 15,10
  have eq71 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq10 eq15 -- superposition 15,10
  have eq75 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ X4) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4))) ◇ (X4 ◇ ((X4 ◇ X4) ◇ X0)))) ◇ X0)) := superpose eq9 eq15 -- superposition 15,9
  have eq93 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ X4) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X4 ◇ ((X4 ◇ X4) ◇ X0)))) ◇ X0)) := superpose eq10 eq75 -- forward demodulation 75,10
  have eq95 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq10 eq71 -- forward demodulation 71,10
  have eq96 (X0 X1 X2 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X2 ◇ X2)) := superpose eq61 eq69 -- forward demodulation 69,61
  have eq102 (X1 X3 X4 : G) : ((X3 ◇ X3) ◇ X4) = ((X1 ◇ X1) ◇ X4) := superpose eq20 eq93 -- forward demodulation 93,20
  have eq103 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq10 eq96 -- forward demodulation 96,10
  have eq142 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ (X3 ◇ ((X5 ◇ X5) ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ X2)))))))) = X0 := superpose eq11 eq10 -- superposition 10,11
  have eq145 (X0 X1 X2 X3 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ (X3 ◇ ((X5 ◇ X5) ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ X2)))))) = X0 := superpose eq95 eq142 -- forward demodulation 142,95
  have eq175 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ (X3 ◇ X2)))) = X0 := superpose eq95 eq145 -- forward demodulation 145,95
  have eq259 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq103 eq7 -- superposition 7,103
  have eq609 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ X3)) ◇ X0) = X3 := superpose eq21 eq21 -- superposition 21,21
  have eq1150 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq102 eq259 -- superposition 259,102
  have eq1395 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X0))) = X3 := superpose eq10 eq175 -- superposition 175,10
  have eq1401 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) = ((X4 ◇ X4) ◇ (X2 ◇ (X0 ◇ ((X0 ◇ X0) ◇ X3)))) := superpose eq6 eq175 -- superposition 175,6
  have eq1420 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X2 ◇ X2) ◇ (X0 ◇ X1)) := superpose eq10 eq175 -- superposition 175,10
  have eq1436 (X0 X2 X3 X4 : G) : (X0 ◇ (X3 ◇ X2)) = (X0 ◇ ((X4 ◇ X4) ◇ (X2 ◇ X3))) := superpose eq175 eq21 -- superposition 21,175
  have eq1460 (X0 X1 X2 X3 X4 X5 : G) : (((X2 ◇ X2) ◇ (((X1 ◇ X0) ◇ (X3 ◇ X3)) ◇ (X4 ◇ ((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))))))) ◇ (X0 ◇ X1)) = X4 := superpose eq175 eq11 -- superposition 11,175
  have eq1473 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ (((X1 ◇ X0) ◇ (X3 ◇ X3)) ◇ (X4 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))))) ◇ (X0 ◇ X1)) = X4 := superpose eq95 eq1460 -- forward demodulation 1460,95
  have eq1502 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) = ((X0 ◇ ((X0 ◇ X0) ◇ X3)) ◇ X2) := superpose eq1420 eq1401 -- forward demodulation 1401,1420
  have eq1508 (X0 X2 X3 : G) : ((X3 ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) = X3 := superpose eq1420 eq1395 -- forward demodulation 1395,1420
  have eq1537 (X0 X1 X3 X4 : G) : (((X4 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ ((X1 ◇ X0) ◇ (X3 ◇ X3))) ◇ (X0 ◇ X1)) = X4 := superpose eq1420 eq1473 -- forward demodulation 1473,1420
  have eq1554 (X0 X2 X3 : G) : (X0 ◇ (X2 ◇ X3)) = ((X0 ◇ ((X0 ◇ X0) ◇ X3)) ◇ X2) := superpose eq1420 eq1502 -- forward demodulation 1502,1420
  have eq1582 (X0 X1 X4 : G) : (((X4 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X4 := superpose eq10 eq1537 -- forward demodulation 1537,10
  have eq1603 (X0 X1 X4 : G) : ((X4 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X4 := superpose eq10 eq1582 -- forward demodulation 1582,10
  have eq2909 (X0 X1 X2 X3 : G) : (X0 ◇ X3) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X3 ◇ X2)) := superpose eq1508 eq6 -- superposition 6,1508
  have eq2916 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ ((X4 ◇ X4) ◇ (X3 ◇ (X5 ◇ ((X5 ◇ X5) ◇ X2))))) = (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) ◇ X5) := superpose eq1508 eq11 -- superposition 11,1508
  have eq2989 (X0 X2 X3 X4 X5 : G) : (X0 ◇ ((X4 ◇ X4) ◇ (X3 ◇ (X5 ◇ ((X5 ◇ X5) ◇ X2))))) = ((X0 ◇ (X2 ◇ X3)) ◇ X5) := superpose eq1420 eq2916 -- forward demodulation 2916,1420
  have eq2995 (X0 X2 X3 : G) : (X0 ◇ X3) = ((X0 ◇ X2) ◇ (X3 ◇ X2)) := superpose eq1420 eq2909 -- forward demodulation 2909,1420
  have eq3051 (X0 X2 X3 X5 : G) : ((X0 ◇ (X2 ◇ X3)) ◇ X5) = (X0 ◇ ((X5 ◇ ((X5 ◇ X5) ◇ X2)) ◇ X3)) := superpose eq1436 eq2989 -- forward demodulation 2989,1436
  have eq3084 (X0 X2 X3 X5 : G) : (X0 ◇ (X5 ◇ (X3 ◇ X2))) = ((X0 ◇ (X2 ◇ X3)) ◇ X5) := superpose eq1554 eq3051 -- forward demodulation 3051,1554
  have eq4008 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3)) = (((X4 ◇ X4) ◇ ((X2 ◇ X0) ◇ (((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3))))) ◇ X1) := superpose eq1603 eq11 -- superposition 11,1603
  have eq4082 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3)) = ((X4 ◇ X4) ◇ (X1 ◇ ((((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3))) ◇ (X2 ◇ X0)))) := superpose eq3084 eq4008 -- forward demodulation 4008,3084
  have eq4164 (X0 X1 X2 X3 : G) : ((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3)) = (((((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3))) ◇ (X2 ◇ X0)) ◇ X1) := superpose eq1420 eq4082 -- forward demodulation 4082,1420
  have eq4219 (X0 X1 X2 X3 : G) : ((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3)) = ((((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3))) ◇ (X1 ◇ (X0 ◇ X2))) := superpose eq3084 eq4164 -- forward demodulation 4164,3084
  have eq4254 (X0 X1 X2 X3 : G) : ((X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) ◇ (X3 ◇ X3)) = ((X0 ◇ X2) ◇ X1) := superpose eq1420 eq4219 -- forward demodulation 4219,1420
  have eq4277 (X0 X1 X2 X3 : G) : ((X0 ◇ X2) ◇ X1) = (X0 ◇ ((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ X1))) := superpose eq3084 eq4254 -- forward demodulation 4254,3084
  have eq4296 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2))) = ((X0 ◇ X2) ◇ X1) := superpose eq1436 eq4277 -- forward demodulation 4277,1436
  have eq4446 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X2) ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0)))) := superpose eq51 eq9 -- superposition 9,51
  have eq4572 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X2) ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq1436 eq4446 -- forward demodulation 4446,1436
  have eq4696 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X2) ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ X0) := superpose eq10 eq4572 -- forward demodulation 4572,10
  have eq5694 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X0 ◇ X0) ◇ (X4 ◇ ((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X4) ◇ ((X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1)))) ◇ (((X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1)))) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1))))) ◇ X6)))))) = X6 := superpose eq63 eq9 -- superposition 9,63
  have eq5796 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X4) ◇ ((X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1)))) ◇ (((X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1)))) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1))))) ◇ X6)))) ◇ X4) = X6 := superpose eq1420 eq5694 -- forward demodulation 5694,1420
  have eq5962 (X0 X1 X2 X3 X6 : G) : ((X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1)))) ◇ (((X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1)))) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1))))) ◇ X6)) = X6 := superpose eq609 eq5796 -- forward demodulation 5796,609
  have eq6104 (X0 X1 X2 X3 X6 : G) : (X2 ◇ ((((X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1)))) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1))))) ◇ X6) ◇ ((((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1)) ◇ (X3 ◇ X3)))) = X6 := superpose eq3084 eq5962 -- forward demodulation 5962,3084
  have eq6226 (X0 X1 X2 X3 X6 : G) : (X2 ◇ (((((((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1)) ◇ (X3 ◇ X3)) ◇ ((((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1)) ◇ (X3 ◇ X3))) ◇ X6) ◇ ((((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1)) ◇ (X3 ◇ X3)))) = X6 := superpose eq4696 eq6104 -- forward demodulation 6104,4696
  have eq6330 (X0 X1 X2 X3 X6 : G) : (X2 ◇ ((((((X0 ◇ X0) ◇ X2) ◇ ((X3 ◇ X3) ◇ (X1 ◇ X1))) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((X3 ◇ X3) ◇ (X1 ◇ X1)))) ◇ X6) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((X3 ◇ X3) ◇ (X1 ◇ X1))))) = X6 := superpose eq3084 eq6226 -- forward demodulation 6226,3084
  have eq6405 (X0 X1 X2 X6 : G) : (X2 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X6) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((((X0 ◇ X0) ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X1 ◇ X1))))) = X6 := superpose eq37 eq6330 -- forward demodulation 6330,37
  have eq6464 (X0 X1 X2 X6 : G) : (X2 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X6) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X2))) = X6 := superpose eq4296 eq6405 -- forward demodulation 6405,4296
  have eq6512 (X0 X1 X2 X6 : G) : (X2 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X6) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X1)))) = X6 := superpose eq3084 eq6464 -- forward demodulation 6464,3084
  have eq6549 (X0 X1 X2 X6 : G) : (X2 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X6) ◇ ((X0 ◇ X0) ◇ X2))) = X6 := superpose eq10 eq6512 -- forward demodulation 6512,10
  have eq6580 (X0 X1 X2 X6 : G) : (X2 ◇ (((X1 ◇ X1) ◇ (X6 ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X0) ◇ X2))) = X6 := superpose eq3084 eq6549 -- forward demodulation 6549,3084
  have eq6605 (X0 X1 X2 X6 : G) : (X2 ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((X1 ◇ X1) ◇ X6)))) = X6 := superpose eq3084 eq6580 -- forward demodulation 6580,3084
  have eq6621 (X0 X1 X2 X6 : G) : (X2 ◇ (((X1 ◇ X1) ◇ X6) ◇ ((X0 ◇ X0) ◇ X2))) = X6 := superpose eq1436 eq6605 -- forward demodulation 6605,1436
  have eq6745 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq2995 eq1150 -- superposition 1150,2995
  subsumption eq6745 eq6621

theorem Equation42323216_implies_Equation121884995 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation121884995 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation121885893_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation121885893 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X3)))) ◇ (X3 ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ ((X4 ◇ X4) ◇ (X2 ◇ X2))))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X4 ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X4 ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ ((X5 ◇ X5) ◇ (X3 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X2)))))))) ◇ X0) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq15 (X0 X1 X2 X3 X5 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) = (((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) := superpose eq8 eq8 -- superposition 8,8
  have eq19 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X2 ◇ ((X4 ◇ X4) ◇ (X1 ◇ X1))))) = (((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))))) ◇ (X4 ◇ X1)) := superpose eq8 eq8 -- superposition 8,8
  have eq25 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3))))) = ((X4 ◇ X4) ◇ (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3))))) := superpose eq8 eq8 -- superposition 8,8
  have eq27 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ ((X1 ◇ X1) ◇ X3)) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq28 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X4 ◇ X4) ◇ (X5 ◇ (X6 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))))) ◇ ((X3 ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X1 ◇ X1)))) ◇ X5)) = X6 := superpose eq8 eq6 -- superposition 6,8
  have eq32 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ ((X3 ◇ X3) ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3))))) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq75 (X0 X1 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) = X0 := superpose eq27 eq27 -- superposition 27,27
  have eq233 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = ((X3 ◇ X3) ◇ (X2 ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1))))) := superpose eq15 eq32 -- superposition 32,15
  have eq268 (X0 X4 : G) : (X0 ◇ X0) = (X4 ◇ X4) := superpose eq32 eq233 -- forward demodulation 233,32
  have eq325 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq268 eq75 -- superposition 75,268
  have eq331 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))))) = X3 := superpose eq268 eq32 -- superposition 32,268
  have eq336 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq268 eq7 -- superposition 7,268
  have eq354 (X0 X1 X2 : G) : (X1 ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) = X1 := superpose eq268 eq75 -- superposition 75,268
  have eq355 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) := superpose eq268 eq32 -- superposition 32,268
  have eq372 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ X0)))) = X3 := superpose eq354 eq331 -- forward demodulation 331,354
  have eq383 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) = X3 := superpose eq325 eq372 -- forward demodulation 372,325
  have eq492 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X4 ◇ X4) ◇ (X5 ◇ ((X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))) ◇ ((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ (X6 ◇ X6)))))) = (((X7 ◇ X7) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))))) ◇ (X5 ◇ (X6 ◇ X6))) := superpose eq25 eq8 -- superposition 8,25
  have eq501 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X4 ◇ X4) ◇ (X5 ◇ ((X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))) ◇ ((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ (X6 ◇ X6)))))) = (((X7 ◇ X7) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))))) ◇ X5) := superpose eq325 eq492 -- forward demodulation 492,325
  have eq533 (X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))) ◇ X5) = ((X4 ◇ X4) ◇ (X5 ◇ ((X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))) ◇ ((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ (X6 ◇ X6)))))) := superpose eq383 eq501 -- forward demodulation 501,383
  have eq554 (X1 X2 X3 X4 X5 : G) : ((X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))) ◇ X5) = ((X4 ◇ X4) ◇ (X5 ◇ (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))))) := superpose eq354 eq533 -- forward demodulation 533,354
  have eq569 (X1 X2 X4 X5 : G) : ((X1 ◇ X2) ◇ X5) = ((X4 ◇ X4) ◇ (X5 ◇ (X1 ◇ X2))) := superpose eq354 eq554 -- forward demodulation 554,354
  have eq590 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X5 ◇ X5) ◇ (X4 ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X2 ◇ X2))))) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X2 ◇ X2))))) ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X2 ◇ X2)))))))))) ◇ (X2 ◇ X4)) := superpose eq6 eq19 -- superposition 19,6
  have eq598 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1)))) ◇ ((X2 ◇ X2) ◇ X1)))) = (((X5 ◇ X5) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1)) ◇ ((X4 ◇ X4) ◇ (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1))) ◇ ((X4 ◇ X4) ◇ (X4 ◇ X4)))))) ◇ (X2 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1)))) := superpose eq8 eq19 -- superposition 19,8
  have eq619 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ ((X2 ◇ X2) ◇ (X4 ◇ X4))))) = (((X5 ◇ X5) ◇ (X4 ◇ (X3 ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))))) ◇ (X2 ◇ X4)) := superpose eq268 eq19 -- superposition 19,268
  have eq624 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) = (((X4 ◇ X4) ◇ (X3 ◇ (X3 ◇ (X0 ◇ X0)))) ◇ (X2 ◇ X3)) := superpose eq268 eq19 -- superposition 19,268
  have eq639 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ (X6 ◇ ((((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X2))) ◇ ((X3 ◇ X1) ◇ (X3 ◇ X1)))))) = (((X7 ◇ X7) ◇ ((X3 ◇ X1) ◇ (X6 ◇ (((X3 ◇ X1) ◇ (X3 ◇ X1)) ◇ (X6 ◇ X6))))) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) := superpose eq15 eq19 -- superposition 19,15
  have eq641 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)) ◇ (X5 ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)))))) = (((X6 ◇ X6) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ (X5 ◇ X5))))) ◇ X0) := superpose eq27 eq19 -- superposition 19,27
  have eq664 (X0 X1 X2 X3 X5 : G) : (((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) = (((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))))) ◇ (X3 ◇ X1)) := superpose eq19 eq8 -- superposition 8,19
  have eq707 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X4 ◇ X4) ◇ (X5 ◇ ((X1 ◇ X3) ◇ ((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ (X3 ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))))) ◇ ((X6 ◇ X6) ◇ (X3 ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2)))))))))) = (((X7 ◇ X7) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))))) ◇ (X5 ◇ ((X6 ◇ X6) ◇ (X3 ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))))))) := superpose eq19 eq8 -- superposition 8,19
  have eq716 (X0 X1 X2 X3 X4 X5 X7 : G) : ((X4 ◇ X4) ◇ (X5 ◇ ((X1 ◇ X3) ◇ ((X5 ◇ X5) ◇ (((X2 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) ◇ X3) ◇ ((X2 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) ◇ X3)))))) = (((X7 ◇ X7) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))))) ◇ (X5 ◇ ((X2 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) ◇ X3))) := superpose eq569 eq707 -- forward demodulation 707,569
  have eq751 (X1 X2 X3 X5 : G) : (((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) = (((X2 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X1) ◇ (X3 ◇ X1)) := superpose eq569 eq664 -- forward demodulation 664,569
  have eq768 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)) ◇ (X5 ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)))))) = (((X5 ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ (X5 ◇ X5))) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X0) := superpose eq569 eq641 -- forward demodulation 641,569
  have eq770 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ (X6 ◇ ((((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X2))) ◇ ((X3 ◇ X1) ◇ (X3 ◇ X1)))))) = (((X6 ◇ (((X3 ◇ X1) ◇ (X3 ◇ X1)) ◇ (X6 ◇ X6))) ◇ (X3 ◇ X1)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) := superpose eq569 eq639 -- forward demodulation 639,569
  have eq781 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) = (((X3 ◇ (X0 ◇ X0)) ◇ X3) ◇ (X2 ◇ X3)) := superpose eq569 eq624 -- forward demodulation 624,569
  have eq786 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ ((X2 ◇ X2) ◇ (X4 ◇ X4))))) = (((X3 ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))) ◇ X4) ◇ (X2 ◇ X4)) := superpose eq569 eq619 -- forward demodulation 619,569
  have eq801 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1)))) ◇ ((X2 ◇ X2) ◇ X1)))) = (((X5 ◇ X5) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1)) ◇ ((X4 ◇ X4) ◇ (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1))) ◇ ((X4 ◇ X4) ◇ (X4 ◇ X4)))))) ◇ X2) := superpose eq354 eq598 -- forward demodulation 598,354
  have eq809 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X2 ◇ X2))))) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X2 ◇ X2))))) ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X2 ◇ X2)))))))) ◇ X4) ◇ (X2 ◇ X4)) := superpose eq569 eq590 -- forward demodulation 590,569
  have eq821 (X0 X1 X2 X3 X4 X5 X7 : G) : ((X4 ◇ X4) ◇ (X5 ◇ ((X1 ◇ X3) ◇ ((X5 ◇ X5) ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3)))))) = (((X7 ◇ X7) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))))) ◇ (X5 ◇ (X2 ◇ X3))) := superpose eq75 eq716 -- forward demodulation 716,75
  have eq854 (X1 X2 X3 X5 : G) : (((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) = ((X2 ◇ X1) ◇ (X3 ◇ X1)) := superpose eq75 eq751 -- forward demodulation 751,75
  have eq871 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)) ◇ (X5 ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)))))) = ((X5 ◇ ((X3 ◇ X3) ◇ X4)) ◇ X0) := superpose eq75 eq768 -- forward demodulation 768,75
  have eq873 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ (X6 ◇ ((((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X2))) ◇ ((X3 ◇ X1) ◇ (X3 ◇ X1)))))) = ((X6 ◇ (X3 ◇ X1)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) := superpose eq75 eq770 -- forward demodulation 770,75
  have eq882 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) = ((X3 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq325 eq781 -- forward demodulation 781,325
  have eq887 (X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ ((X2 ◇ X2) ◇ (X4 ◇ X4))))) = ((X3 ◇ X4) ◇ (X2 ◇ X4)) := superpose eq354 eq786 -- forward demodulation 786,354
  have eq902 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1)))) ◇ ((X2 ◇ X2) ◇ X1)))) = ((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1))) ◇ X2) := superpose eq355 eq801 -- forward demodulation 801,355
  have eq910 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X2 ◇ X2))))) ◇ X4) ◇ (X2 ◇ X4)) := superpose eq75 eq809 -- forward demodulation 809,75
  have eq921 (X0 X1 X2 X3 X4 X5 : G) : ((X4 ◇ X4) ◇ (X5 ◇ ((X1 ◇ X3) ◇ ((X5 ◇ X5) ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3)))))) = (((X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))) ◇ (X0 ◇ X0)) ◇ (X5 ◇ (X2 ◇ X3))) := superpose eq569 eq821 -- forward demodulation 821,569
  have eq969 (X0 X2 X3 X4 X5 : G) : ((X5 ◇ ((X3 ◇ X3) ◇ X4)) ◇ X0) = ((X5 ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3)) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)))) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X4 ◇ X3))) := superpose eq569 eq871 -- forward demodulation 871,569
  have eq971 (X1 X2 X3 X4 X5 X6 : G) : ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ (X6 ◇ ((((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X2))) ◇ ((X3 ◇ X1) ◇ (X3 ◇ X1)))))) = ((X6 ◇ (X3 ◇ X1)) ◇ ((X2 ◇ X1) ◇ (X3 ◇ X1))) := superpose eq854 eq873 -- forward demodulation 873,854
  have eq979 (X2 X3 : G) : ((X3 ◇ X3) ◇ (X2 ◇ X3)) = ((X3 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ X2) := superpose eq569 eq882 -- forward demodulation 882,569
  have eq983 (X2 X3 X4 : G) : ((X3 ◇ X4) ◇ (X2 ◇ X4)) = ((X3 ◇ ((X2 ◇ X2) ◇ (X4 ◇ X4))) ◇ X2) := superpose eq569 eq887 -- forward demodulation 887,569
  have eq996 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1)))) ◇ ((X2 ◇ X2) ◇ X1)))) = (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ X2) := superpose eq569 eq902 -- forward demodulation 902,569
  have eq1004 (X0 X1 X2 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((((X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X2 ◇ X2))) ◇ (X4 ◇ X4)) ◇ X4) ◇ (X2 ◇ X4)) := superpose eq569 eq910 -- forward demodulation 910,569
  have eq1015 (X1 X2 X3 X4 X5 : G) : ((X4 ◇ X4) ◇ (X5 ◇ ((X1 ◇ X3) ◇ ((X5 ◇ X5) ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3)))))) = ((X1 ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ X3)))) ◇ (X5 ◇ (X2 ◇ X3))) := superpose eq325 eq921 -- forward demodulation 921,325
  have eq1057 (X0 X3 X4 X5 : G) : ((X5 ◇ ((X3 ◇ X3) ◇ X4)) ◇ X0) = ((X5 ◇ ((((X0 ◇ X3) ◇ (X4 ◇ X3)) ◇ ((X0 ◇ X3) ◇ (X4 ◇ X3))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)))) ◇ ((X0 ◇ X3) ◇ (X4 ◇ X3))) := superpose eq854 eq969 -- forward demodulation 969,854
  have eq1059 (X1 X2 X3 X5 X6 : G) : ((X6 ◇ (X3 ◇ X1)) ◇ ((X2 ◇ X1) ◇ (X3 ◇ X1))) = ((X6 ◇ ((((X5 ◇ X5) ◇ (X1 ◇ X2)) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X2))) ◇ ((X3 ◇ X1) ◇ (X3 ◇ X1)))) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X2))) := superpose eq569 eq971 -- forward demodulation 971,569
  have eq1064 (X2 X3 : G) : (X3 ◇ X2) = ((X3 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq75 eq979 -- forward demodulation 979,75
  have eq1068 (X2 X3 X4 : G) : (X3 ◇ X2) = ((X3 ◇ X4) ◇ (X2 ◇ X4)) := superpose eq354 eq983 -- forward demodulation 983,354
  have eq1081 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1)))) ◇ ((X2 ◇ X2) ◇ X1)))) = (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X2) := superpose eq569 eq996 -- forward demodulation 996,569
  have eq1089 (X0 X1 X2 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X2 ◇ X2))) ◇ X4) ◇ (X2 ◇ X4)) := superpose eq325 eq1004 -- forward demodulation 1004,325
  have eq1100 (X1 X2 X3 X4 X5 : G) : ((X4 ◇ X4) ◇ (X5 ◇ ((X1 ◇ X3) ◇ ((X5 ◇ X5) ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3)))))) = ((X1 ◇ X2) ◇ (X5 ◇ (X2 ◇ X3))) := superpose eq354 eq1015 -- forward demodulation 1015,354
  have eq1126 (X0 X3 X4 X5 : G) : ((X5 ◇ ((X3 ◇ X3) ◇ X4)) ◇ X0) = (X5 ◇ ((X0 ◇ X3) ◇ (X4 ◇ X3))) := superpose eq354 eq1057 -- forward demodulation 1057,354
  have eq1128 (X1 X2 X3 X5 X6 : G) : (X6 ◇ ((X5 ◇ X5) ◇ (X1 ◇ X2))) = ((X6 ◇ (X3 ◇ X1)) ◇ ((X2 ◇ X1) ◇ (X3 ◇ X1))) := superpose eq354 eq1059 -- forward demodulation 1059,354
  have eq1140 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ X2) = ((X3 ◇ X3) ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ ((X2 ◇ X2) ◇ X1)))) := superpose eq1064 eq1081 -- forward demodulation 1081,1064
  have eq1148 (X0 X1 X2 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X2 ◇ X2))) ◇ X2) := superpose eq1068 eq1089 -- forward demodulation 1089,1068
  have eq1154 (X1 X2 X3 X5 : G) : ((X1 ◇ X2) ◇ (X5 ◇ (X2 ◇ X3))) = (((X1 ◇ X3) ◇ ((X5 ◇ X5) ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3)))) ◇ X5) := superpose eq569 eq1100 -- forward demodulation 1100,569
  have eq1177 (X0 X3 X4 X5 : G) : ((X5 ◇ ((X3 ◇ X3) ◇ X4)) ◇ X0) = (X5 ◇ (X0 ◇ X4)) := superpose eq1068 eq1126 -- forward demodulation 1126,1068
  have eq1179 (X1 X2 X5 X6 : G) : (X6 ◇ ((X5 ◇ X5) ◇ (X1 ◇ X2))) = (X6 ◇ (X2 ◇ X1)) := superpose eq1068 eq1128 -- forward demodulation 1128,1068
  have eq1183 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ X2) = ((((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ ((X2 ◇ X2) ◇ X1)) ◇ X2) := superpose eq569 eq1140 -- forward demodulation 1140,569
  have eq1191 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ X2) := superpose eq354 eq1148 -- forward demodulation 1148,354
  have eq1195 (X1 X2 X3 X5 : G) : ((X1 ◇ X3) ◇ X5) = ((X1 ◇ X2) ◇ (X5 ◇ (X2 ◇ X3))) := superpose eq354 eq1154 -- forward demodulation 1154,354
  have eq1209 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ X2) = (((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1)))) ◇ (X2 ◇ X1)) := superpose eq1177 eq1183 -- forward demodulation 1183,1177
  have eq1226 (X1 X2 : G) : ((X2 ◇ X2) ◇ X2) = ((((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ X1) ◇ (X2 ◇ X1)) := superpose eq854 eq1209 -- forward demodulation 1209,854
  have eq1237 (X1 X2 : G) : ((X2 ◇ X2) ◇ X2) = (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ X2) := superpose eq1068 eq1226 -- forward demodulation 1226,1068
  have eq1243 (X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = ((X2 ◇ X2) ◇ X2) := superpose eq1191 eq1237 -- forward demodulation 1237,1191
  have eq1281 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X3 ◇ X3) ◇ (X1 ◇ (X4 ◇ ((X1 ◇ X1) ◇ X0))))) = (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ X4) := superpose eq325 eq9 -- superposition 9,325
  have eq1353 (X0 X1 X3 X4 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X3 ◇ X3) ◇ (X1 ◇ (X4 ◇ ((X1 ◇ X1) ◇ X0))))) = ((X1 ◇ X0) ◇ X4) := superpose eq1191 eq1281 -- forward demodulation 1281,1191
  have eq1388 (X0 X1 X3 X4 : G) : ((X1 ◇ X0) ◇ X4) = ((X1 ◇ (X4 ◇ ((X1 ◇ X1) ◇ X0))) ◇ (X3 ◇ X3)) := superpose eq569 eq1353 -- forward demodulation 1353,569
  have eq1420 (X0 X1 X4 : G) : (X1 ◇ (X4 ◇ ((X1 ◇ X1) ◇ X0))) = ((X1 ◇ X0) ◇ X4) := superpose eq325 eq1388 -- forward demodulation 1388,325
  have eq1632 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X6 ◇ X6) ◇ ((X4 ◇ (X3 ◇ ((X4 ◇ X4) ◇ (X2 ◇ X2)))) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2))))) ◇ (X5 ◇ (X4 ◇ (X3 ◇ ((X4 ◇ X4) ◇ (X2 ◇ X2)))))) = (X0 ◇ (X5 ◇ (X4 ◇ (X3 ◇ ((X4 ◇ X4) ◇ (X2 ◇ X2)))))) := superpose eq28 eq15 -- superposition 15,28
  have eq1642 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (((X3 ◇ (X4 ◇ ((X3 ◇ X3) ◇ (X5 ◇ X5)))) ◇ X6) ◇ ((X2 ◇ X2) ◇ (((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ (((X8 ◇ X8) ◇ (X5 ◇ X4)) ◇ (X3 ◇ X5))))) ◇ ((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ (((X8 ◇ X8) ◇ (X5 ◇ X4)) ◇ (X3 ◇ X5)))))))))) = (((X9 ◇ X9) ◇ X0) ◇ (X2 ◇ ((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ (((X8 ◇ X8) ◇ (X5 ◇ X4)) ◇ (X3 ◇ X5))))))) := superpose eq28 eq8 -- superposition 8,28
  have eq1654 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (((X3 ◇ (X4 ◇ ((X3 ◇ X3) ◇ (X5 ◇ X5)))) ◇ X6) ◇ ((X2 ◇ X2) ◇ (((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ (((X8 ◇ X8) ◇ (X5 ◇ X4)) ◇ (X3 ◇ X5))))) ◇ ((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ (((X8 ◇ X8) ◇ (X5 ◇ X4)) ◇ (X3 ◇ X5)))))))))) = (((X9 ◇ X9) ◇ X0) ◇ (X2 ◇ ((X0 ◇ (((X8 ◇ X8) ◇ (X5 ◇ X4)) ◇ (X3 ◇ X5))) ◇ X6))) := superpose eq1179 eq1642 -- forward demodulation 1642,1179
  have eq1663 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X6 ◇ X6) ◇ (((X4 ◇ (X2 ◇ X2)) ◇ X3) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2))))) ◇ (X5 ◇ ((X4 ◇ (X2 ◇ X2)) ◇ X3))) = (X0 ◇ (X5 ◇ ((X4 ◇ (X2 ◇ X2)) ◇ X3))) := superpose eq1420 eq1632 -- forward demodulation 1632,1420
  have eq1804 (X0 X1 X2 X3 X4 X5 X6 X7 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (((X3 ◇ (X4 ◇ ((X3 ◇ X3) ◇ (X5 ◇ X5)))) ◇ X6) ◇ ((X2 ◇ X2) ◇ (((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ ((X4 ◇ X5) ◇ (X3 ◇ X5))))) ◇ ((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ ((X4 ◇ X5) ◇ (X3 ◇ X5)))))))))) = (((X9 ◇ X9) ◇ X0) ◇ (X2 ◇ ((X0 ◇ ((X4 ◇ X5) ◇ (X3 ◇ X5))) ◇ X6))) := superpose eq854 eq1654 -- forward demodulation 1654,854
  have eq1813 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X6 ◇ X6) ◇ ((X4 ◇ X3) ◇ (X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2))))) ◇ (X5 ◇ (X4 ◇ X3))) = (X0 ◇ (X5 ◇ (X4 ◇ X3))) := superpose eq325 eq1663 -- forward demodulation 1663,325
  have eq1947 (X0 X1 X2 X3 X4 X5 X6 X7 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ (((X3 ◇ (X4 ◇ ((X3 ◇ X3) ◇ (X5 ◇ X5)))) ◇ X6) ◇ ((X2 ◇ X2) ◇ (((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ (X4 ◇ X3)))) ◇ ((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ (X4 ◇ X3))))))))) = (((X9 ◇ X9) ◇ X0) ◇ (X2 ◇ ((X0 ◇ (X4 ◇ X3)) ◇ X6))) := superpose eq1068 eq1804 -- forward demodulation 1804,1068
  have eq1956 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (X5 ◇ (X4 ◇ X3))) = (((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2))) ◇ (X4 ◇ X3)) ◇ (X5 ◇ (X4 ◇ X3))) := superpose eq854 eq1813 -- forward demodulation 1813,854
  have eq2089 (X0 X2 X3 X4 X5 X6 X7 X9 : G) : (((X9 ◇ X9) ◇ X0) ◇ (X2 ◇ ((X0 ◇ (X4 ◇ X3)) ◇ X6))) = ((((X3 ◇ (X4 ◇ ((X3 ◇ X3) ◇ (X5 ◇ X5)))) ◇ X6) ◇ ((X2 ◇ X2) ◇ (((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ (X4 ◇ X3)))) ◇ ((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ (X4 ◇ X3))))))) ◇ X2) := superpose eq569 eq1947 -- forward demodulation 1947,569
  have eq2098 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (X5 ◇ (X4 ◇ X3))) = ((X0 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2))) ◇ X5) := superpose eq1068 eq1956 -- forward demodulation 1956,1068
  have eq2230 (X0 X2 X3 X4 X5 X6 X7 X9 : G) : (((X9 ◇ X9) ◇ X0) ◇ (X2 ◇ ((X0 ◇ (X4 ◇ X3)) ◇ X6))) = (((X3 ◇ (X4 ◇ ((X3 ◇ X3) ◇ (X5 ◇ X5)))) ◇ X6) ◇ (X2 ◇ (((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ (X4 ◇ X3)))) ◇ ((X7 ◇ X7) ◇ (X6 ◇ (X0 ◇ (X4 ◇ X3))))))) := superpose eq1177 eq2089 -- forward demodulation 2089,1177
  have eq2239 (X0 X2 X3 X4 X5 : G) : (X0 ◇ (X5 ◇ (X4 ◇ X3))) = ((X0 ◇ ((X3 ◇ X2) ◇ (X4 ◇ X2))) ◇ X5) := superpose eq854 eq2098 -- forward demodulation 2098,854
  have eq2366 (X0 X2 X3 X4 X5 X6 X9 : G) : (((X9 ◇ X9) ◇ X0) ◇ (X2 ◇ ((X0 ◇ (X4 ◇ X3)) ◇ X6))) = (((X3 ◇ (X4 ◇ ((X3 ◇ X3) ◇ (X5 ◇ X5)))) ◇ X6) ◇ X2) := superpose eq325 eq2230 -- forward demodulation 2230,325
  have eq2373 (X0 X3 X4 X5 : G) : (X0 ◇ (X5 ◇ (X4 ◇ X3))) = ((X0 ◇ (X3 ◇ X4)) ◇ X5) := superpose eq1068 eq2239 -- forward demodulation 2239,1068
  have eq2483 (X0 X2 X3 X4 X5 X6 X9 : G) : (((X9 ◇ X9) ◇ X0) ◇ (X2 ◇ ((X0 ◇ (X4 ◇ X3)) ◇ X6))) = ((((X3 ◇ (X5 ◇ X5)) ◇ X4) ◇ X6) ◇ X2) := superpose eq1420 eq2366 -- forward demodulation 2366,1420
  have eq2574 (X0 X2 X3 X4 X5 X6 X9 : G) : (((X9 ◇ X9) ◇ X0) ◇ (X2 ◇ ((X0 ◇ (X4 ◇ X3)) ◇ X6))) = (((X3 ◇ (X4 ◇ (X5 ◇ X5))) ◇ X6) ◇ X2) := superpose eq2373 eq2483 -- forward demodulation 2483,2373
  have eq2657 (X0 X2 X3 X4 X5 X6 X9 : G) : (((X9 ◇ X9) ◇ X0) ◇ (X2 ◇ ((X0 ◇ (X4 ◇ X3)) ◇ X6))) = ((X3 ◇ (X6 ◇ ((X5 ◇ X5) ◇ X4))) ◇ X2) := superpose eq2373 eq2574 -- forward demodulation 2574,2373
  have eq2727 (X0 X2 X3 X4 X5 X6 X9 : G) : (((X9 ◇ X9) ◇ X0) ◇ (X2 ◇ ((X0 ◇ (X4 ◇ X3)) ◇ X6))) = (X3 ◇ (X2 ◇ (((X5 ◇ X5) ◇ X4) ◇ X6))) := superpose eq2373 eq2657 -- forward demodulation 2657,2373
  have eq2788 (X0 X2 X3 X4 X5 X6 X9 : G) : (X3 ◇ (X2 ◇ (((X5 ◇ X5) ◇ X4) ◇ X6))) = (((X9 ◇ X9) ◇ X0) ◇ (X2 ◇ (X0 ◇ (X6 ◇ (X3 ◇ X4))))) := superpose eq2373 eq2727 -- forward demodulation 2727,2373
  have eq2841 (X2 X3 X4 X5 X6 X9 : G) : (X3 ◇ (X2 ◇ (((X5 ◇ X5) ◇ X4) ◇ X6))) = (((X9 ◇ X9) ◇ (X6 ◇ (X3 ◇ X4))) ◇ X2) := superpose eq1195 eq2788 -- forward demodulation 2788,1195
  have eq2889 (X2 X3 X4 X5 X6 X9 : G) : (X3 ◇ (X2 ◇ (((X5 ◇ X5) ◇ X4) ◇ X6))) = ((X9 ◇ X9) ◇ (X2 ◇ ((X3 ◇ X4) ◇ X6))) := superpose eq2373 eq2841 -- forward demodulation 2841,2373
  have eq2928 (X2 X3 X4 X5 X6 : G) : (X3 ◇ (X2 ◇ (((X5 ◇ X5) ◇ X4) ◇ X6))) = (((X3 ◇ X4) ◇ X6) ◇ X2) := superpose eq569 eq2889 -- forward demodulation 2889,569
  have eq8449 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1243 eq336 -- superposition 336,1243
  have eq8507 : sK0 ≠ (((sK1 ◇ sK1) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK0) ◇ sK2)) := superpose eq2928 eq8449 -- forward demodulation 8449,2928
  have eq8585 : sK0 ≠ ((sK1 ◇ sK1) ◇ ((sK1 ◇ sK1) ◇ sK0)) := superpose eq1068 eq8507 -- forward demodulation 8507,1068
  subsumption eq8585 eq383

theorem Equation42323216_implies_Equation121885893 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation121885893 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation121886499_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation121886499 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1)))) ◇ (X1 ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 : G) : (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X1 ◇ (X0 ◇ ((X4 ◇ X4) ◇ (X3 ◇ X3))))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X2)))))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1)))) ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1))))) ◇ ((X1 ◇ X2) ◇ (X4 ◇ ((X5 ◇ X5) ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1)))))))) ◇ X0) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq14 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X3 ◇ (X0 ◇ ((X4 ◇ X4) ◇ (X2 ◇ X2)))))) ◇ (X1 ◇ ((X3 ◇ X3) ◇ (((X5 ◇ X5) ◇ X1) ◇ X0)))) = X3 := superpose eq6 eq9 -- superposition 9,6
  have eq31 (X0 X1 X2 X5 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X1)) = (((X0 ◇ X0) ◇ (X5 ◇ X2)) ◇ (X0 ◇ X5)) := superpose eq8 eq8 -- superposition 8,8
  have eq44 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0))))) = (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X1 ◇ (X2 ◇ ((X5 ◇ X5) ◇ (X4 ◇ X4))))) := superpose eq8 eq8 -- superposition 8,8
  have eq46 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X0)) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq57 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ ((X2 ◇ ((X3 ◇ X3) ◇ X1)) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X0))))) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq82 (X0 X1 X3 X4 : G) : (X0 ◇ ((X3 ◇ X3) ◇ X1)) = (X0 ◇ ((X4 ◇ X4) ◇ X1)) := superpose eq6 eq46 -- superposition 46,6
  have eq84 (X0 X1 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) = X0 := superpose eq46 eq46 -- superposition 46,46
  have eq461 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = (((X3 ◇ X3) ◇ (X0 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)))) ◇ (X3 ◇ X0)) := superpose eq82 eq6 -- superposition 6,82
  have eq491 (X1 X4 : G) : (X1 ◇ X1) = (X4 ◇ X4) := superpose eq6 eq461 -- forward demodulation 461,6
  have eq691 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq491 eq84 -- superposition 84,491
  have eq703 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X0)) ◇ ((X4 ◇ X4) ◇ (X1 ◇ X1))))) = X3 := superpose eq491 eq57 -- superposition 57,491
  have eq707 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq491 eq7 -- superposition 7,491
  have eq729 (X0 X1 X2 : G) : (X1 ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))) = X1 := superpose eq491 eq84 -- superposition 84,491
  have eq755 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ X0)))) = X3 := superpose eq729 eq703 -- forward demodulation 703,729
  have eq772 (X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X3)) = X3 := superpose eq691 eq755 -- forward demodulation 755,691
  have eq778 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) = X3 := superpose eq691 eq772 -- forward demodulation 772,691
  have eq1305 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq82 eq707 -- superposition 707,82
  have eq1434 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X0 ◇ (X2 ◇ ((X5 ◇ X5) ◇ (X4 ◇ X4)))))) ◇ ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)))) = X0 := superpose eq82 eq14 -- superposition 14,82
  have eq1457 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0))))) ◇ ((X0 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X0)) ◇ X3) = (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X0 ◇ ((X3 ◇ ((X4 ◇ X4) ◇ X0)) ◇ ((X6 ◇ X6) ◇ (X5 ◇ X5)))))) := superpose eq14 eq10 -- superposition 10,14
  have eq1459 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X0 ◇ (X4 ◇ ((X6 ◇ X6) ◇ (X5 ◇ X5)))))) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ X4)) ◇ (X0 ◇ ((X7 ◇ X7) ◇ (X1 ◇ X1))))) := superpose eq14 eq57 -- superposition 57,14
  have eq1495 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X0 ◇ (X4 ◇ ((X6 ◇ X6) ◇ (X5 ◇ X5)))))) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ X4)) ◇ X0)) := superpose eq729 eq1459 -- forward demodulation 1459,729
  have eq1497 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0))))) ◇ ((X0 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X0)) ◇ X3) = (X0 ◇ ((X3 ◇ ((X4 ◇ X4) ◇ X0)) ◇ ((X6 ◇ X6) ◇ (X5 ◇ X5)))) := superpose eq778 eq1457 -- forward demodulation 1457,778
  have eq1520 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X0 ◇ (X2 ◇ ((X5 ◇ X5) ◇ (X4 ◇ X4)))))) ◇ ((X1 ◇ X1) ◇ X2)) = X0 := superpose eq778 eq1434 -- forward demodulation 1434,778
  have eq1646 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X0 ◇ (X4 ◇ ((X6 ◇ X6) ◇ (X5 ◇ X5)))))) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X4)) ◇ X0)) := superpose eq691 eq1495 -- forward demodulation 1495,691
  have eq1648 (X0 X1 X2 X3 X4 : G) : (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0))))) ◇ ((X0 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X0)) ◇ X3) = (X0 ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0))) := superpose eq729 eq1497 -- forward demodulation 1497,729
  have eq1666 (X0 X1 X2 X4 X5 : G) : ((X0 ◇ (X2 ◇ ((X5 ◇ X5) ◇ (X4 ◇ X4)))) ◇ ((X1 ◇ X1) ◇ X2)) = X0 := superpose eq778 eq1520 -- forward demodulation 1520,778
  have eq1780 (X0 X1 X3 X4 X5 X6 : G) : (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X0 ◇ (X4 ◇ ((X6 ◇ X6) ◇ (X5 ◇ X5)))))) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X4 ◇ X0)) := superpose eq778 eq1646 -- forward demodulation 1646,778
  have eq1782 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0))) = (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0))))) ◇ (X0 ◇ X0)) ◇ X3) := superpose eq729 eq1648 -- forward demodulation 1648,729
  have eq1796 (X0 X1 X2 : G) : ((X0 ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) = X0 := superpose eq729 eq1666 -- forward demodulation 1666,729
  have eq1877 (X0 X1 X3 X4 X5 X6 : G) : (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X0 ◇ (X4 ◇ ((X6 ◇ X6) ◇ (X5 ◇ X5)))))) = ((X1 ◇ X1) ◇ (X4 ◇ X0)) := superpose eq691 eq1780 -- forward demodulation 1780,691
  have eq1879 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0))) = ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0))))) ◇ X3) := superpose eq691 eq1782 -- forward demodulation 1782,691
  have eq1930 (X0 X1 X4 X5 X6 : G) : (X0 ◇ (X4 ◇ ((X6 ◇ X6) ◇ (X5 ◇ X5)))) = ((X1 ◇ X1) ◇ (X4 ◇ X0)) := superpose eq778 eq1877 -- forward demodulation 1877,778
  have eq1932 (X0 X3 X4 : G) : ((X0 ◇ X0) ◇ X3) = (X0 ◇ (X3 ◇ ((X4 ◇ X4) ◇ X0))) := superpose eq1796 eq1879 -- forward demodulation 1879,1796
  have eq1955 (X0 X1 X4 : G) : (X0 ◇ X4) = ((X1 ◇ X1) ◇ (X4 ◇ X0)) := superpose eq729 eq1930 -- forward demodulation 1930,729
  have eq1994 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((((X3 ◇ X3) ◇ (X0 ◇ (X2 ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))))) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X1))) ◇ sK0) ◇ sK2) ◇ (((((X3 ◇ X3) ◇ (X0 ◇ (X2 ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))))) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X1))) ◇ sK1) ◇ sK2))) := superpose eq8 eq1305 -- superposition 1305,8
  have eq2015 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((((X3 ◇ X3) ◇ (X0 ◇ (X2 ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))))) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X1))) ◇ sK0) ◇ sK2) ◇ (((((X3 ◇ X3) ◇ (X0 ◇ (X2 ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))))) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X1))) ◇ sK1) ◇ sK2))) := superpose eq1955 eq1994 -- forward demodulation 1994,1955
  have eq2047 (X0 X1 X2 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((((X2 ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ X0) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X1))) ◇ sK0) ◇ sK2) ◇ (((((X2 ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) ◇ X0) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X1))) ◇ sK1) ◇ sK2))) := superpose eq1955 eq2015 -- forward demodulation 2015,1955
  have eq2061 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X2 ◇ X0) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X1))) ◇ sK0) ◇ sK2) ◇ ((((X2 ◇ X0) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X1))) ◇ sK1) ◇ sK2))) := superpose eq729 eq2047 -- forward demodulation 2047,729
  have eq2336 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X4 ◇ X4) ◇ (X5 ◇ (X1 ◇ (X2 ◇ ((X6 ◇ X6) ◇ (X7 ◇ X7)))))) ◇ (X4 ◇ X5)) = (((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0)))))) ◇ (X4 ◇ ((X7 ◇ X7) ◇ (X7 ◇ X7)))) := superpose eq44 eq31 -- superposition 31,44
  have eq2345 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X4 ◇ X4) ◇ (X5 ◇ (X1 ◇ (X2 ◇ ((X6 ◇ X6) ◇ (X7 ◇ X7)))))) ◇ (X4 ◇ X5)) = (((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0)))))) ◇ X4) := superpose eq729 eq2336 -- forward demodulation 2336,729
  have eq2583 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0)))) ◇ X4) = (((X4 ◇ X4) ◇ (X5 ◇ (X1 ◇ (X2 ◇ ((X6 ◇ X6) ◇ (X7 ◇ X7)))))) ◇ (X4 ◇ X5)) := superpose eq778 eq2345 -- forward demodulation 2345,778
  have eq2801 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0)))) ◇ X4) = (((X1 ◇ (X2 ◇ ((X6 ◇ X6) ◇ (X7 ◇ X7)))) ◇ X5) ◇ (X4 ◇ X5)) := superpose eq1955 eq2583 -- forward demodulation 2583,1955
  have eq3000 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ (X2 ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0)))) ◇ X4) = (((X1 ◇ X2) ◇ X5) ◇ (X4 ◇ X5)) := superpose eq729 eq2801 -- forward demodulation 2801,729
  have eq3165 (X1 X2 X4 X5 : G) : ((X1 ◇ X2) ◇ X4) = (((X1 ◇ X2) ◇ X5) ◇ (X4 ◇ X5)) := superpose eq729 eq3000 -- forward demodulation 3000,729
  have eq3410 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X0))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X0))) ◇ sK1) ◇ sK2))) := superpose eq82 eq2061 -- superposition 2061,82
  have eq3411 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X0))) ◇ sK0) ◇ (((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X1 ◇ X0))) ◇ sK1))) := superpose eq3165 eq3410 -- forward demodulation 3410,3165
  have eq3477 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ sK0) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ sK1))) := superpose eq1955 eq3411 -- forward demodulation 3411,1955
  have eq3539 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ sK0)) := superpose eq1932 eq3477 -- forward demodulation 3477,1932
  subsumption eq3539 eq778

theorem Equation42323216_implies_Equation121886499 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation121886499 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation121886561_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation121886561 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X3)))) ◇ (X3 ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ (X4 ◇ X4))))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X4 ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X0) ◇ (X3 ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X4)))))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X4 ◇ ((((X5 ◇ X5) ◇ (X3 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X2)))) ◇ ((X5 ◇ X5) ◇ (X3 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X2))))) ◇ ((X5 ◇ X5) ◇ (X3 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X2)))))))) ◇ X0) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X4 ◇ X2)) = ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ ((X4 ◇ X4) ◇ (X4 ◇ X4))))) := superpose eq10 eq8 -- forward demodulation 8,10
  have eq13 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X4 ◇ X2)) = ((X3 ◇ X3) ◇ (X4 ◇ X0)) := superpose eq10 eq12 -- forward demodulation 12,10
  have eq17 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X2 ◇ (X1 ◇ ((X2 ◇ X2) ◇ X2)))) = X1 := superpose eq10 eq6 -- superposition 6,10
  have eq19 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ X2) = (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X0)) := superpose eq10 eq6 -- superposition 6,10
  have eq20 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ ((X0 ◇ X0) ◇ X2)) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq23 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X2)) = X3 := superpose eq10 eq20 -- forward demodulation 20,10
  have eq30 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ (X6 ◇ (X3 ◇ X2))) = (((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) ◇ (X6 ◇ (X5 ◇ X5))) := superpose eq13 eq13 -- superposition 13,13
  have eq31 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X2 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X1)))) = (X0 ◇ (X2 ◇ X1)) := superpose eq6 eq13 -- superposition 13,6
  have eq48 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X4 ◇ X4) ◇ (X5 ◇ (X3 ◇ X2))) ◇ ((X6 ◇ X6) ◇ X5)) = ((X7 ◇ X7) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) := superpose eq13 eq13 -- superposition 13,13
  have eq66 (X0 X1 X2 X3 : G) : (X3 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1))) = X3 := superpose eq13 eq10 -- superposition 10,13
  have eq75 (X0 X1 X2 X3 X7 : G) : (X3 ◇ X2) = ((X7 ◇ X7) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) := superpose eq23 eq48 -- forward demodulation 48,23
  have eq77 (X0 X1 X2 X3 X4 X6 X7 : G) : ((X7 ◇ X7) ◇ (X6 ◇ (X3 ◇ X2))) = (((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) ◇ X6) := superpose eq10 eq30 -- forward demodulation 30,10
  have eq83 (X2 X3 X6 X7 : G) : ((X7 ◇ X7) ◇ (X6 ◇ (X3 ◇ X2))) = ((X3 ◇ X2) ◇ X6) := superpose eq75 eq77 -- forward demodulation 77,75
  have eq92 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X3 ◇ X3) ◇ (X2 ◇ (X0 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))))) := superpose eq6 eq17 -- superposition 17,6
  have eq94 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = ((X3 ◇ X3) ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X2 ◇ X2) ◇ X1)))) := superpose eq13 eq17 -- superposition 17,13
  have eq115 (X0 X1 X2 X4 : G) : (X4 ◇ X4) = ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X2 ◇ X2) ◇ X1)) ◇ X2) := superpose eq83 eq94 -- forward demodulation 94,83
  have eq117 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ (X2 ◇ (X2 ◇ X2))) := superpose eq31 eq92 -- forward demodulation 92,31
  have eq128 (X2 X4 : G) : (X2 ◇ X2) = (X4 ◇ X4) := superpose eq23 eq115 -- forward demodulation 115,23
  have eq129 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ X2) := superpose eq10 eq117 -- forward demodulation 117,10
  have eq175 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X4) ◇ ((X5 ◇ X5) ◇ ((X0 ◇ X0) ◇ X0)))))) ◇ (X4 ◇ X2)) = X0 := superpose eq9 eq13 -- superposition 13,9
  have eq176 (X0 X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ (X4 ◇ ((X3 ◇ X3) ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)))))) = (X0 ◇ (X4 ◇ X2)) := superpose eq9 eq13 -- superposition 13,9
  have eq186 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (X4 ◇ X2)) = (((X3 ◇ X3) ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ X4) := superpose eq83 eq176 -- forward demodulation 176,83
  have eq187 (X0 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X4) ◇ ((X5 ◇ X5) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ X2) ◇ (X4 ◇ X2)) = X0 := superpose eq83 eq175 -- forward demodulation 175,83
  have eq221 (X0 X1 X2 X4 : G) : (X0 ◇ (X4 ◇ X2)) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ X0)) ◇ X4) := superpose eq31 eq186 -- forward demodulation 186,31
  have eq222 (X0 X2 X4 X5 : G) : ((((X5 ◇ X5) ◇ (((X4 ◇ X4) ◇ X4) ◇ X0)) ◇ X2) ◇ (X4 ◇ X2)) = X0 := superpose eq31 eq187 -- forward demodulation 187,31
  have eq246 (X0 X2 X4 : G) : (X0 ◇ (X4 ◇ X2)) = ((X0 ◇ ((X2 ◇ X2) ◇ X2)) ◇ X4) := superpose eq129 eq221 -- forward demodulation 221,129
  have eq247 (X0 X2 X4 : G) : (((X0 ◇ ((X4 ◇ X4) ◇ X4)) ◇ X2) ◇ (X4 ◇ X2)) = X0 := superpose eq129 eq222 -- forward demodulation 222,129
  have eq264 (X0 X2 X4 : G) : ((X0 ◇ (X2 ◇ X4)) ◇ (X4 ◇ X2)) = X0 := superpose eq246 eq247 -- forward demodulation 247,246
  have eq317 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq128 eq7 -- superposition 7,128
  have eq442 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2)))) ◇ (X0 ◇ (((((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2)))) ◇ ((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2))))) ◇ (((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2)))) ◇ ((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2)))))) ◇ (((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2)))) ◇ ((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2))))))))) = (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) ◇ X6) := superpose eq6 eq11 -- superposition 11,6
  have eq449 (X0 X1 X2 X3 X4 : G) : ((((X3 ◇ X3) ◇ (X1 ◇ (X4 ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X3 ◇ X3) ◇ (X1 ◇ (X4 ◇ ((X0 ◇ X0) ◇ X0))))) ◇ ((X3 ◇ X3) ◇ (X1 ◇ (X4 ◇ ((X0 ◇ X0) ◇ X0))))) = (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ X4) := superpose eq10 eq11 -- superposition 11,10
  have eq481 (X0 X1 X3 X4 : G) : ((((X3 ◇ X3) ◇ (X1 ◇ (X4 ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X3 ◇ X3) ◇ (X1 ◇ (X4 ◇ ((X0 ◇ X0) ◇ X0))))) ◇ ((X3 ◇ X3) ◇ (X1 ◇ (X4 ◇ ((X0 ◇ X0) ◇ X0))))) = ((X1 ◇ X0) ◇ X4) := superpose eq129 eq449 -- forward demodulation 449,129
  have eq488 (X0 X2 X3 X4 X5 X6 : G) : ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2)))) ◇ (X0 ◇ (((((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2)))) ◇ ((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2))))) ◇ (((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2)))) ◇ ((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2)))))) ◇ (((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2)))) ◇ ((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2))))))))) = ((X0 ◇ (X2 ◇ X3)) ◇ X6) := superpose eq129 eq442 -- forward demodulation 442,129
  have eq549 (X0 X1 X3 X4 : G) : ((X1 ◇ X0) ◇ X4) = ((X1 ◇ (X4 ◇ ((X0 ◇ X0) ◇ X0))) ◇ (X3 ◇ X3)) := superpose eq83 eq481 -- forward demodulation 481,83
  have eq555 (X0 X2 X3 X5 X6 : G) : ((X0 ◇ (X2 ◇ X3)) ◇ X6) = (X0 ◇ (((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2)))) ◇ (((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2)))) ◇ ((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2))))))) := superpose eq31 eq488 -- forward demodulation 488,31
  have eq614 (X0 X1 X4 : G) : (X1 ◇ (X4 ◇ ((X0 ◇ X0) ◇ X0))) = ((X1 ◇ X0) ◇ X4) := superpose eq10 eq549 -- forward demodulation 549,10
  have eq620 (X0 X2 X3 X5 X6 : G) : ((X0 ◇ (X2 ◇ X3)) ◇ X6) = (X0 ◇ ((X5 ◇ X5) ◇ (X3 ◇ (X6 ◇ ((X2 ◇ X2) ◇ X2))))) := superpose eq10 eq555 -- forward demodulation 555,10
  have eq658 (X0 X2 X3 X6 : G) : ((X0 ◇ (X2 ◇ X3)) ◇ X6) = (X0 ◇ (X6 ◇ (X3 ◇ X2))) := superpose eq31 eq620 -- forward demodulation 620,31
  have eq762 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = ((X3 ◇ X3) ◇ (X2 ◇ X0)) := superpose eq264 eq13 -- superposition 13,264
  have eq801 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq129 eq762 -- forward demodulation 762,129
  have eq1396 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ sK1) ◇ sK2))) := superpose eq19 eq317 -- superposition 317,19
  have eq1415 (X0 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ sK0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ sK1))) := superpose eq801 eq1396 -- forward demodulation 1396,801
  have eq1511 (X0 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ sK0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (sK1 ◇ (X0 ◇ X0))))) := superpose eq658 eq1415 -- forward demodulation 1415,658
  have eq1588 (X0 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq19 eq1511 -- forward demodulation 1511,19
  have eq1646 (X0 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ sK0)) := superpose eq614 eq1588 -- forward demodulation 1588,614
  have eq1695 (X0 : G) : sK0 ≠ (sK0 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq129 eq1646 -- forward demodulation 1646,129
  subsumption eq1695 eq66

theorem Equation42323216_implies_Equation121886561 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation121886561 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation113071420_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation113071420
#print axioms HNAllLaws.Equation113072228_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation113072228
#print axioms HNAllLaws.Equation113072290_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation113072290
#print axioms HNAllLaws.Equation113072321_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation113072321
#print axioms HNAllLaws.Equation113072356_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation113072356
#print axioms HNAllLaws.Equation121882187_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation121882187
#print axioms HNAllLaws.Equation121884995_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation121884995
#print axioms HNAllLaws.Equation121885893_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation121885893
#print axioms HNAllLaws.Equation121886499_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation121886499
#print axioms HNAllLaws.Equation121886561_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation121886561
