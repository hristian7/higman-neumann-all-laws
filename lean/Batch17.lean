import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation42323216_implies_Equation149948457 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation149948457 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation149948639_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation149948639 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ X3)))) ◇ X3) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ (X3 ◇ X4))))) ◇ (X5 ◇ X0))) ◇ X4) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ (X4 ◇ (X2 ◇ X5))))) = (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ X5) := superpose eq6 eq6 -- superposition 6,6
  have eq16 (X0 X1 : G) : (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1)) ◇ (X0 ◇ X0)) = X1 := superpose eq6 eq8 -- superposition 8,6
  have eq49 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) ◇ X3) ◇ (X1 ◇ X3)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq59 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ (X1 ◇ (((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X3 ◇ (X5 ◇ X6)))) ◇ X6))))) = X2 := superpose eq9 eq8 -- superposition 8,9
  have eq71 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) = X2 := superpose eq6 eq59 -- forward demodulation 59,6
  have eq80 (X0 X1 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) = X0 := superpose eq16 eq6 -- superposition 6,16
  have eq98 (X0 X1 X2 X3 X5 X6 : G) : (X2 ◇ (X5 ◇ (X1 ◇ X3))) = (((((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) ◇ X3) ◇ X6) ◇ (X5 ◇ X6)) := superpose eq9 eq49 -- superposition 49,9
  have eq144 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq80 eq49 -- superposition 49,80
  have eq167 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X0))) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) = X2 := superpose eq80 eq6 -- superposition 6,80
  have eq168 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X0))) = X2 := superpose eq80 eq167 -- forward demodulation 167,80
  have eq202 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0))) ◇ ((X3 ◇ (X2 ◇ X2)) ◇ X0))) = X3 := superpose eq16 eq71 -- superposition 71,16
  have eq213 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq80 eq71 -- superposition 71,80
  have eq217 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) = (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0)) := superpose eq71 eq6 -- superposition 6,71
  have eq244 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X2)))) ◇ ((X3 ◇ (X2 ◇ X2)) ◇ X0))) = X3 := superpose eq217 eq202 -- forward demodulation 202,217
  have eq248 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X0) ◇ ((X3 ◇ (X2 ◇ X2)) ◇ X0))) = X3 := superpose eq168 eq244 -- forward demodulation 244,168
  have eq251 (X2 X3 : G) : (X3 ◇ (X2 ◇ X2)) = X3 := superpose eq168 eq248 -- forward demodulation 248,168
  have eq274 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X2)) := superpose eq251 eq49 -- superposition 49,251
  have eq280 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X3)) ◇ X5) = ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ ((X4 ◇ X4) ◇ X5))))) := superpose eq251 eq9 -- superposition 9,251
  have eq315 (X1 X2 X3 X4 X5 : G) : (X3 ◇ X5) = ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ ((X4 ◇ X4) ◇ X5))))) := superpose eq213 eq280 -- forward demodulation 280,213
  have eq437 (X0 X1 X2 : G) : (X2 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0))) = ((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0))) ◇ X0) := superpose eq49 eq213 -- superposition 213,49
  have eq470 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((X3 ◇ X3) ◇ X0))))) := superpose eq213 eq71 -- superposition 71,213
  have eq473 (X0 X3 : G) : (X0 ◇ X0) = (X3 ◇ X3) := superpose eq315 eq470 -- forward demodulation 470,315
  have eq492 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) = (X2 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0))) := superpose eq144 eq437 -- forward demodulation 437,144
  have eq507 (X0 X1 X2 : G) : (X2 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0))) = (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ X1)) := superpose eq217 eq492 -- forward demodulation 492,217
  have eq511 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0))) := superpose eq274 eq507 -- forward demodulation 507,274
  have eq858 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X1 ◇ X1)) = X2 := superpose eq473 eq16 -- superposition 16,473
  have eq871 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq473 eq7 -- superposition 7,473
  have eq922 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) = X2 := superpose eq251 eq858 -- forward demodulation 858,251
  have eq1270 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X1 ◇ (X3 ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2))))))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X1 ◇ (X3 ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2))))))) ◇ sK1) ◇ sK2))) := superpose eq9 eq871 -- superposition 871,9
  have eq1275 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((X2 ◇ (X1 ◇ (X3 ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2))))) ◇ ((((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X1 ◇ (X3 ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ X3) ◇ X2))))))) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq98 eq1270 -- forward demodulation 1270,98
  have eq1276 (X0 X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ ((X2 ◇ (X1 ◇ ((X4 ◇ X4) ◇ X2))) ◇ ((((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ (X1 ◇ ((X4 ◇ X4) ◇ X2))))) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq511 eq1275 -- forward demodulation 1275,511
  have eq1277 (X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ ((X2 ◇ (X1 ◇ ((X4 ◇ X4) ◇ X2))) ◇ (((X2 ◇ X2) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq315 eq1276 -- forward demodulation 1276,315
  have eq1719 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((X1 ◇ X1) ◇ sK0)))) := superpose eq213 eq1277 -- superposition 1277,213
  have eq1776 (X0 X1 : G) : sK0 ≠ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ sK0)) := superpose eq511 eq1719 -- forward demodulation 1719,511
  subsumption eq1776 eq922

theorem Equation42323216_implies_Equation149948639 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation149948639 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation149955111 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation149955111 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation149955500_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation149955500 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ (X2 ◇ X3)))) ◇ X3) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ (X0 ◇ (X3 ◇ X4)))) ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ (X0 ◇ (X3 ◇ X4))))) ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ (X0 ◇ (X3 ◇ X4))))) ◇ (X5 ◇ X0))) ◇ X4) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X4) ◇ (X0 ◇ (X4 ◇ (X2 ◇ X5))))) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ X0)) ◇ X5) := superpose eq6 eq6 -- superposition 6,6
  have eq25 (X0 X1 X2 X3 X6 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ X3) = (((X6 ◇ X6) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ X3) := superpose eq9 eq9 -- superposition 9,9
  have eq36 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ X3) = ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X5) ◇ (((X6 ◇ X6) ◇ X6) ◇ (X5 ◇ (X6 ◇ (((X7 ◇ X7) ◇ X7) ◇ (X2 ◇ (X7 ◇ (X1 ◇ X3))))))))) := superpose eq9 eq9 -- superposition 9,9
  have eq37 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ X3) ◇ (X1 ◇ X3)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq40 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X4 ◇ X4) ◇ ((((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X5 ◇ X5)) ◇ (X6 ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ X3)))) ◇ (((X7 ◇ X7) ◇ X7) ◇ (X2 ◇ (X7 ◇ (X1 ◇ X3))))) = X6 := superpose eq9 eq6 -- superposition 6,9
  have eq41 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X2 ◇ (X3 ◇ X4)) ◇ (X1 ◇ (X3 ◇ X4))))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq44 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X1 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X3) ◇ (X4 ◇ (X3 ◇ X5)))))))) ◇ X5) = X4 := superpose eq9 eq6 -- superposition 6,9
  have eq73 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X5) ◇ (X3 ◇ (X5 ◇ X6)))) ◇ X6))))) = X0 := superpose eq8 eq9 -- superposition 9,8
  have eq79 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3)))) = X0 := superpose eq6 eq73 -- forward demodulation 73,6
  have eq139 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X1) = (X0 ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))))) := superpose eq79 eq37 -- superposition 37,79
  have eq143 (X0 X2 X3 X4 : G) : ((X0 ◇ X3) ◇ (X2 ◇ X3)) = ((X0 ◇ X4) ◇ (X2 ◇ X4)) := superpose eq79 eq37 -- superposition 37,79
  have eq244 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ X0) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ X0))) := superpose eq143 eq7 -- superposition 7,143
  have eq365 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ X0) ◇ (X1 ◇ X0)) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq143 eq244 -- superposition 244,143
  have eq535 (X0 X1 X2 X3 X4 X5 : G) : (X5 ◇ X5) = ((X4 ◇ X4) ◇ (((X3 ◇ X3) ◇ X3) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ (X3 ◇ (((X1 ◇ X1) ◇ X1) ◇ X2))))) := superpose eq25 eq79 -- superposition 79,25
  have eq574 (X0 X5 : G) : (X0 ◇ X0) = (X5 ◇ X5) := superpose eq41 eq535 -- forward demodulation 535,41
  have eq600 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ (X2 ◇ X3)) ◇ (X1 ◇ (X2 ◇ X3))))) ◇ X0) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ ((X4 ◇ X4) ◇ sK0)))) := superpose eq41 eq365 -- superposition 365,41
  have eq619 (X0 X4 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ ((X4 ◇ X4) ◇ sK0)))) := superpose eq41 eq600 -- forward demodulation 600,41
  have eq900 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ X1) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ X1))) := superpose eq143 eq619 -- superposition 619,143
  have eq1180 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ (X1 ◇ sK1)) ◇ (((sK1 ◇ sK1) ◇ X0) ◇ (X1 ◇ X0)))) := superpose eq143 eq900 -- superposition 900,143
  have eq4858 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ ((X2 ◇ X2) ◇ sK1)) ◇ (((sK1 ◇ sK1) ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X0 ◇ (X4 ◇ X5)) ◇ (X3 ◇ (X4 ◇ X5))))) ◇ X0))) := superpose eq41 eq1180 -- superposition 1180,41
  have eq4876 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ ((X2 ◇ X2) ◇ sK1)) ◇ (X0 ◇ X0))) := superpose eq41 eq4858 -- forward demodulation 4858,41
  have eq5695 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ X1) ◇ (((X2 ◇ X2) ◇ sK1) ◇ X1))) := superpose eq143 eq4876 -- superposition 4876,143
  have eq6506 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : (((X4 ◇ X4) ◇ ((((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ (X5 ◇ X5)) ◇ (((((X6 ◇ X6) ◇ X6) ◇ ((X6 ◇ X6) ◇ X6)) ◇ ((X6 ◇ X6) ◇ X6)) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)) ◇ X3)))) ◇ (((X8 ◇ X8) ◇ X8) ◇ (X2 ◇ (X8 ◇ (X1 ◇ X3))))) = X6 := superpose eq36 eq44 -- superposition 44,36
  have eq6567 (X6 : G) : ((((X6 ◇ X6) ◇ X6) ◇ ((X6 ◇ X6) ◇ X6)) ◇ ((X6 ◇ X6) ◇ X6)) = X6 := superpose eq40 eq6506 -- forward demodulation 6506,40
  have eq8028 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ (X0 ◇ sK0)))) := superpose eq37 eq5695 -- superposition 5695,37
  have eq65885 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq574 eq8028 -- superposition 8028,574
  have eq66617 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ (((X2 ◇ X2) ◇ sK1) ◇ (X0 ◇ X0)))) := superpose eq574 eq65885 -- superposition 65885,574
  have eq68285 (X0 : G) : sK0 ≠ ((((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK0)) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq139 eq66617 -- superposition 66617,139
  have eq68578 : sK0 ≠ sK0 := superpose eq6567 eq68285 -- superposition 68285,6567
  subsumption eq68578 rfl

theorem Equation42323216_implies_Equation149955500 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation149955500 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation149955907_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation149955907 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ (X3 ◇ X1)))) ◇ X1) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ (X4 ◇ X1))))) ◇ (X5 ◇ X0))) ◇ X1) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((X3 ◇ X1) ◇ (X3 ◇ X1)) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X0 ◇ (X5 ◇ (X3 ◇ X1))))) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X1) := superpose eq6 eq6 -- superposition 6,6
  have eq16 (X0 X1 X2 : G) : ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ X2)) = X1 := superpose eq6 eq8 -- superposition 8,6
  have eq35 (X0 X1 X2 X3 X6 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ X0) = (((X0 ◇ X0) ◇ (((X6 ◇ X6) ◇ X2) ◇ X3)) ◇ X0) := superpose eq9 eq9 -- superposition 9,9
  have eq43 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ X2) = ((((X2 ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0))) ◇ X0)) ◇ (X2 ◇ (X0 ◇ X0))) := superpose eq9 eq6 -- superposition 6,9
  have eq45 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ X0) ◇ (X2 ◇ X0)) = X3 := superpose eq9 eq6 -- superposition 6,9
  have eq55 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ X0)))) ◇ X0) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ X0)))) ◇ X0)) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X6 ◇ X3) ◇ (X5 ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ X0)))) ◇ X0))))) = X6 := superpose eq9 eq8 -- superposition 8,9
  have eq65 (X3 X4 X5 X6 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X6 ◇ X3) ◇ (X5 ◇ X3)))) = X6 := superpose eq6 eq55 -- forward demodulation 55,6
  have eq73 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq16 eq16 -- superposition 16,16
  have eq77 (X0 X1 X2 : G) : (((X2 ◇ X2) ◇ X0) ◇ X1) = (((X1 ◇ X1) ◇ X0) ◇ X1) := superpose eq16 eq6 -- superposition 6,16
  have eq79 (X0 X1 X2 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) = X0 := superpose eq16 eq6 -- superposition 6,16
  have eq95 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq79 eq73 -- forward demodulation 73,79
  have eq109 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ (X1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) := superpose eq16 eq45 -- superposition 45,16
  have eq130 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ X1) := superpose eq79 eq109 -- forward demodulation 109,79
  have eq133 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = (((X1 ◇ X1) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) ◇ X1) := superpose eq77 eq130 -- forward demodulation 130,77
  have eq134 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = ((X0 ◇ X0) ◇ X1) := superpose eq79 eq133 -- forward demodulation 133,79
  have eq138 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq79 eq79 -- superposition 79,79
  have eq162 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X2 := superpose eq79 eq16 -- superposition 16,79
  have eq164 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) = ((X2 ◇ X2) ◇ (X3 ◇ X3)) := superpose eq79 eq16 -- superposition 16,79
  have eq186 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (((X3 ◇ X3) ◇ X0) ◇ X4)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ X0) = X4 := superpose eq79 eq45 -- superposition 45,79
  have eq194 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) ◇ (((X3 ◇ X3) ◇ X0) ◇ X4)) ◇ X0) = X4 := superpose eq79 eq186 -- forward demodulation 186,79
  have eq206 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X3 ◇ X3)) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) := superpose eq95 eq164 -- forward demodulation 164,95
  have eq207 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq79 eq162 -- forward demodulation 162,79
  have eq227 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ X4)) ◇ X0) = X4 := superpose eq79 eq194 -- forward demodulation 194,79
  have eq239 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X3 ◇ X3)) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq138 eq206 -- forward demodulation 206,138
  have eq240 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq95 eq207 -- forward demodulation 207,95
  have eq253 (X0 X1 X3 X4 : G) : (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X0) ◇ X4)) ◇ X0) = X4 := superpose eq138 eq227 -- forward demodulation 227,138
  have eq264 (X1 X2 X3 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ (X3 ◇ X3)) := superpose eq138 eq239 -- forward demodulation 239,138
  have eq277 (X1 X2 : G) : (X1 ◇ X1) = (X2 ◇ X2) := superpose eq138 eq264 -- forward demodulation 264,138
  have eq286 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) = X2 := superpose eq16 eq65 -- superposition 65,16
  have eq316 (X0 X1 X2 X3 X4 : G) : (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ (X2 ◇ X2)) ◇ (X4 ◇ (X2 ◇ X2)))) = ((((X1 ◇ X1) ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) := superpose eq65 eq45 -- superposition 45,65
  have eq345 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) = (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ (X2 ◇ X2)) ◇ X4)) := superpose eq138 eq316 -- forward demodulation 316,138
  have eq360 (X0 X1 X2 : G) : ((X2 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X2 := superpose eq240 eq286 -- forward demodulation 286,240
  have eq373 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) = (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ X4)) := superpose eq138 eq345 -- forward demodulation 345,138
  have eq386 (X0 X1 X3 X4 : G) : ((X1 ◇ X1) ◇ X0) = (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ X4)) := superpose eq360 eq373 -- forward demodulation 373,360
  have eq414 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X3 ◇ ((X2 ◇ X2) ◇ X1)))) ◇ X1) = X3 := superpose eq138 eq6 -- superposition 6,138
  have eq471 (X1 X2 X3 : G) : ((X3 ◇ ((X2 ◇ X2) ◇ X1)) ◇ X1) = X3 := superpose eq240 eq414 -- forward demodulation 414,240
  have eq556 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ X0) ◇ X1) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ (X5 ◇ (X3 ◇ X3)))))) ◇ X1) := superpose eq65 eq35 -- superposition 35,65
  have eq711 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ X0) ◇ X1) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ X5)))) ◇ X1) := superpose eq138 eq556 -- forward demodulation 556,138
  have eq779 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ X0) ◇ X1) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X0 ◇ X5)))) ◇ X1) := superpose eq138 eq711 -- forward demodulation 711,138
  have eq812 (X0 X1 X2 X4 X5 : G) : (((X1 ◇ X1) ◇ X0) ◇ X1) = (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X0 ◇ X5)))) ◇ X1) := superpose eq138 eq779 -- forward demodulation 779,138
  have eq825 (X0 X1 X4 X5 : G) : (((X1 ◇ X1) ◇ X0) ◇ X1) = ((((X4 ◇ X4) ◇ X5) ◇ (X0 ◇ X5)) ◇ X1) := superpose eq240 eq812 -- forward demodulation 812,240
  have eq923 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq277 eq7 -- superposition 7,277
  have eq1691 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) = (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (((X6 ◇ X6) ◇ X0) ◇ (X0 ◇ X0))) ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ (X0 ◇ X0))) := superpose eq35 eq43 -- superposition 43,35
  have eq1740 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ (((((sK1 ◇ (X0 ◇ X0)) ◇ (sK1 ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0))) ◇ X0)) ◇ (sK1 ◇ (X0 ◇ X0))) ◇ sK2))) := superpose eq43 eq923 -- superposition 923,43
  have eq1829 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ ((((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0))) ◇ X0)) ◇ sK1) ◇ sK2))) := superpose eq138 eq1740 -- forward demodulation 1740,138
  have eq1876 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) = ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) ◇ (((X0 ◇ X0) ◇ (((X6 ◇ X6) ◇ X0) ◇ (X0 ◇ X0))) ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) := superpose eq138 eq1691 -- forward demodulation 1691,138
  have eq1967 (X0 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ ((((sK1 ◇ sK1) ◇ (X0 ◇ X0)) ◇ sK1) ◇ sK2))) := superpose eq253 eq1829 -- forward demodulation 1829,253
  have eq2010 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) = (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) ◇ (((X0 ◇ X0) ◇ (((X6 ◇ X6) ◇ X0) ◇ (X0 ◇ X0))) ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) := superpose eq95 eq1876 -- forward demodulation 1876,95
  have eq2100 (X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq138 eq1967 -- forward demodulation 1967,138
  have eq2132 (X0 X1 X2 X3 X4 X5 : G) : ((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) = (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) := superpose eq253 eq2010 -- forward demodulation 2010,253
  have eq2222 (X0 X1 X2 X3 X4 X5 : G) : ((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) := superpose eq134 eq2132 -- forward demodulation 2132,134
  have eq2263 (X0 X1 X2 X3 X4 X5 : G) : ((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) := superpose eq138 eq2222 -- forward demodulation 2222,138
  have eq2279 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ X2) ◇ X3) = ((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) := superpose eq240 eq2263 -- forward demodulation 2263,240
  have eq2285 (X1 X2 X3 X5 : G) : (((X1 ◇ X1) ◇ X2) ◇ X3) = (((X5 ◇ X5) ◇ X2) ◇ X3) := superpose eq240 eq2279 -- forward demodulation 2279,240
  have eq2295 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq277 eq2100 -- superposition 2100,277
  have eq13330 (X0 X1 X2 X3 X4 : G) : (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X2)) ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X2)) := superpose eq360 eq386 -- superposition 386,360
  have eq13460 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq386 eq2295 -- superposition 2295,386
  have eq13491 (X0 X1 X2 X4 : G) : (X1 ◇ X4) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X2) ◇ (X4 ◇ X2)) := superpose eq386 eq45 -- superposition 45,386
  have eq13663 (X1 X2 X4 : G) : (X1 ◇ X4) = ((X1 ◇ X2) ◇ (X4 ◇ X2)) := superpose eq240 eq13491 -- forward demodulation 13491,240
  have eq13682 (X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ ((((sK1 ◇ sK1) ◇ (X2 ◇ X2)) ◇ sK1) ◇ sK2))) := superpose eq825 eq13460 -- forward demodulation 13460,825
  have eq13768 (X0 X1 X2 : G) : (X2 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X2)) := superpose eq240 eq13330 -- forward demodulation 13330,240
  have eq13850 (X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ (((sK1 ◇ sK1) ◇ (X2 ◇ X2)) ◇ sK1))) := superpose eq13663 eq13682 -- forward demodulation 13682,13663
  have eq13903 (X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ ((X2 ◇ X2) ◇ sK1))) := superpose eq13768 eq13850 -- forward demodulation 13850,13768
  have eq15216 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X3))) = ((X1 ◇ X3) ◇ X0) := superpose eq471 eq13663 -- superposition 13663,471
  have eq18456 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ ((X2 ◇ X2) ◇ sK1))) := superpose eq2285 eq13903 -- superposition 13903,2285
  have eq18585 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0)) := superpose eq15216 eq18456 -- forward demodulation 18456,15216
  have eq18850 (X0 X1 : G) : sK0 ≠ (sK0 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq13768 eq18585 -- forward demodulation 18585,13768
  subsumption eq18850 eq79

theorem Equation42323216_implies_Equation149955907 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation149955907 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation149955913 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation149955913 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation149955925_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation149955925 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ (X3 ◇ X4)))) ◇ X4) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X0 ◇ (X5 ◇ X6))))) ◇ (X7 ◇ X0))) ◇ X6) = X7 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ (X0 ◇ (X6 ◇ (X3 ◇ X7))))) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X7) := superpose eq6 eq6 -- superposition 6,6
  have eq16 (X0 X1 X2 X4 : G) : (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X4 ◇ X4)) = X1 := superpose eq6 eq8 -- superposition 8,6
  have eq38 (X0 X1 X2 X3 X4 X8 X9 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ X4) = (((X8 ◇ X8) ◇ (((X9 ◇ X9) ◇ X2) ◇ X3)) ◇ X4) := superpose eq9 eq9 -- superposition 9,9
  have eq56 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ X4) ◇ (X2 ◇ X4)) = X3 := superpose eq9 eq6 -- superposition 6,9
  have eq65 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ (X4 ◇ X5)) ◇ (X2 ◇ (X4 ◇ X5))))) = X3 := superpose eq9 eq6 -- superposition 6,9
  have eq66 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X4) ◇ (X2 ◇ (((X5 ◇ X5) ◇ (((X6 ◇ X6) ◇ X7) ◇ (X4 ◇ (X7 ◇ X8)))) ◇ X8))))) = X3 := superpose eq9 eq8 -- superposition 8,9
  have eq87 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4)))) = X3 := superpose eq6 eq66 -- forward demodulation 66,6
  have eq140 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X3)) ◇ X4) ◇ ((X2 ◇ X2) ◇ X4)) = X3 := superpose eq16 eq56 -- superposition 56,16
  have eq148 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X3) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X4) ◇ (X3 ◇ X4)) := superpose eq56 eq56 -- superposition 56,56
  have eq166 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq56 eq16 -- superposition 16,56
  have eq193 (X1 X3 X4 : G) : (X1 ◇ X3) = ((X1 ◇ X4) ◇ (X3 ◇ X4)) := superpose eq166 eq148 -- forward demodulation 148,166
  have eq196 (X2 X3 X4 : G) : ((X3 ◇ X4) ◇ ((X2 ◇ X2) ◇ X4)) = X3 := superpose eq166 eq140 -- forward demodulation 140,166
  have eq202 (X2 X3 : G) : (X3 ◇ (X2 ◇ X2)) = X3 := superpose eq193 eq196 -- forward demodulation 196,193
  have eq217 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X4) ◇ (X1 ◇ X4)) := superpose eq202 eq56 -- superposition 56,202
  have eq268 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1) := superpose eq193 eq217 -- forward demodulation 217,193
  have eq280 (X1 X3 : G) : (X1 ◇ X1) = (X3 ◇ X3) := superpose eq166 eq268 -- forward demodulation 268,166
  have eq320 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X0)) = ((X0 ◇ X5) ◇ (X4 ◇ X5)) := superpose eq87 eq87 -- superposition 87,87
  have eq382 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X4) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X0)) := superpose eq193 eq320 -- forward demodulation 320,193
  have eq425 (X0 X1 X4 : G) : (X0 ◇ X4) = ((X1 ◇ X1) ◇ (X4 ◇ X0)) := superpose eq166 eq382 -- forward demodulation 382,166
  have eq558 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq280 eq7 -- superposition 7,280
  have eq584 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X6 ◇ X6) ◇ (((X7 ◇ X7) ◇ X3) ◇ X5)) ◇ X4) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X4)) ◇ (X5 ◇ (X0 ◇ X0)))) := superpose eq280 eq9 -- superposition 9,280
  have eq592 (X0 X2 X3 X4 X5 X6 X7 : G) : (((X6 ◇ X6) ◇ (((X7 ◇ X7) ◇ X3) ◇ X5)) ◇ X4) = ((X5 ◇ (X0 ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X4))) := superpose eq425 eq584 -- forward demodulation 584,425
  have eq600 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq193 eq558 -- forward demodulation 558,193
  have eq631 (X0 X3 X4 X5 X6 X7 : G) : (((X6 ◇ X6) ◇ (((X7 ◇ X7) ◇ X3) ◇ X5)) ◇ X4) = ((X5 ◇ (X0 ◇ X0)) ◇ (X4 ◇ X3)) := superpose eq425 eq592 -- forward demodulation 592,425
  have eq654 (X3 X4 X5 X6 X7 : G) : (((X6 ◇ X6) ◇ (((X7 ◇ X7) ◇ X3) ◇ X5)) ◇ X4) = (X5 ◇ (X4 ◇ X3)) := superpose eq202 eq631 -- forward demodulation 631,202
  have eq665 (X3 X4 X5 X7 : G) : (X5 ◇ (X4 ◇ X3)) = ((X5 ◇ ((X7 ◇ X7) ◇ X3)) ◇ X4) := superpose eq425 eq654 -- forward demodulation 654,425
  have eq749 (X0 X1 X3 X4 X5 X6 X7 X8 : G) : (((X1 ◇ X1) ◇ (X0 ◇ (X7 ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ (X5 ◇ X6)) ◇ (X4 ◇ (X5 ◇ X6)))) ◇ X8)))) ◇ X8) = X7 := superpose eq65 eq6 -- superposition 6,65
  have eq786 (X0 X3 X4 X5 X6 X7 X8 : G) : (((X7 ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ (X5 ◇ X6)) ◇ (X4 ◇ (X5 ◇ X6)))) ◇ X8)) ◇ X0) ◇ X8) = X7 := superpose eq425 eq749 -- forward demodulation 749,425
  have eq849 (X0 X3 X4 X7 X8 : G) : (((X7 ◇ ((((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ X4)) ◇ X8)) ◇ X0) ◇ X8) = X7 := superpose eq193 eq786 -- forward demodulation 786,193
  have eq905 (X0 X3 X7 X8 : G) : (((X7 ◇ (((X3 ◇ X3) ◇ X0) ◇ X8)) ◇ X0) ◇ X8) = X7 := superpose eq193 eq849 -- forward demodulation 849,193
  have eq1081 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ (X5 ◇ X6)) ◇ (X4 ◇ (X5 ◇ X6))))) ◇ X7)) ◇ X8) = (((X9 ◇ X9) ◇ (X0 ◇ X7)) ◇ X8) := superpose eq65 eq38 -- superposition 38,65
  have eq1255 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) ◇ sK0) ◇ ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) ◇ sK1))) := superpose eq38 eq600 -- superposition 600,38
  have eq1284 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) ◇ sK0) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ (sK1 ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))))) := superpose eq665 eq1255 -- forward demodulation 1255,665
  have eq1441 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ (X5 ◇ X6)) ◇ (X4 ◇ (X5 ◇ X6))))) ◇ X7)) ◇ X8) = ((X7 ◇ X0) ◇ X8) := superpose eq425 eq1081 -- forward demodulation 1081,425
  have eq1510 (X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) ◇ sK0) ◇ ((X3 ◇ ((X1 ◇ X1) ◇ X2)) ◇ (sK1 ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))))) := superpose eq425 eq1284 -- forward demodulation 1284,425
  have eq1659 (X0 X2 X3 X4 X5 X6 X7 X8 : G) : ((X7 ◇ X0) ◇ X8) = ((X7 ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ (X5 ◇ X6)) ◇ (X4 ◇ (X5 ◇ X6)))))) ◇ X8) := superpose eq425 eq1441 -- forward demodulation 1441,425
  have eq1727 (X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) ◇ sK0) ◇ (X3 ◇ ((sK1 ◇ (((X5 ◇ X5) ◇ X2) ◇ X3)) ◇ X2)))) := superpose eq665 eq1510 -- forward demodulation 1510,665
  have eq1859 (X0 X3 X4 X5 X6 X7 X8 : G) : ((X7 ◇ X0) ◇ X8) = (X7 ◇ (X8 ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ (X5 ◇ X6)) ◇ (X4 ◇ (X5 ◇ X6)))))) := superpose eq665 eq1659 -- forward demodulation 1659,665
  have eq1919 (X1 X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ ((X1 ◇ X1) ◇ X2)) ◇ (sK0 ◇ (((X5 ◇ X5) ◇ X2) ◇ X3))) ◇ (X3 ◇ ((sK1 ◇ (((X5 ◇ X5) ◇ X2) ◇ X3)) ◇ X2)))) := superpose eq665 eq1727 -- forward demodulation 1727,665
  have eq2030 (X0 X3 X4 X7 X8 : G) : ((X7 ◇ X0) ◇ X8) = (X7 ◇ (X8 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X0 ◇ X4)))) := superpose eq193 eq1859 -- forward demodulation 1859,193
  have eq2086 (X2 X3 X5 : G) : sK0 ≠ (sK1 ◇ ((X3 ◇ ((sK0 ◇ (((X5 ◇ X5) ◇ X2) ◇ X3)) ◇ X2)) ◇ (X3 ◇ ((sK1 ◇ (((X5 ◇ X5) ◇ X2) ◇ X3)) ◇ X2)))) := superpose eq665 eq1919 -- forward demodulation 1919,665
  have eq2157 (X0 X3 X7 X8 : G) : ((X7 ◇ X0) ◇ X8) = (X7 ◇ (X8 ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq193 eq2030 -- forward demodulation 2030,193
  have eq2308 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((sK0 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK1 ◇ X1)))) := superpose eq202 eq2086 -- superposition 2086,202
  have eq2317 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((sK0 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X1)) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq193 eq2308 -- forward demodulation 2308,193
  have eq2354 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((sK0 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X1))) := superpose eq2157 eq2317 -- forward demodulation 2317,2157
  have eq2391 (X0 X1 : G) : sK0 ≠ (((sK0 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq425 eq2354 -- forward demodulation 2354,425
  subsumption eq2391 eq905

theorem Equation42323216_implies_Equation149955925 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation149955925 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation157254554_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation157254554 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ X3) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1))) ◇ X0) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)))) ◇ X5) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ X0) ◇ (((X3 ◇ X3) ◇ X1) ◇ X0)) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (((X3 ◇ X3) ◇ X1) ◇ X2) = (((((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2)) ◇ X0) ◇ X4) ◇ (((X5 ◇ X5) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2)) ◇ X4)) := superpose eq9 eq9 -- superposition 9,9
  have eq12 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) := superpose eq6 eq9 -- superposition 9,6
  have eq13 (X0 X1 X2 X3 : G) : (X0 ◇ (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)))) = X1 := superpose eq9 eq9 -- superposition 9,9
  have eq18 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X1)) ◇ (((X4 ◇ X4) ◇ X3) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X0)))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq19 (X0 X1 X2 X3 X4 X5 : G) : (((X3 ◇ X3) ◇ X1) ◇ X2) = (((((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2)) ◇ X0) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2))) ◇ X5) := superpose eq9 eq6 -- superposition 6,9
  have eq22 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2)) ◇ X0) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2)) ◇ X0) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2)))) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)) ◇ (((X6 ◇ X6) ◇ X7) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2)) ◇ X0) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ X2))))) ◇ X7) = X5 := superpose eq9 eq8 -- superposition 8,9
  have eq28 (X0 X1 X2 X3 : G) : (((((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0))) ◇ X1) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) = X3 := superpose eq9 eq8 -- superposition 8,9
  have eq30 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((((((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ X1))) ◇ X2) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ X1)))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ X1))) ◇ X2) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ X1))))) ◇ X0) ◇ (((X6 ◇ X6) ◇ X7) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ X1))) ◇ X2) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ X1)))))) ◇ X7) = X5 := superpose eq8 eq6 -- superposition 6,8
  have eq82 (X0 X1 X2 X3 : G) : (X0 ◇ (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X2 ◇ X2) ◇ (X2 ◇ (X0 ◇ X0)))))) = X0 := superpose eq18 eq9 -- superposition 9,18
  have eq145 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq82 eq13 -- superposition 13,82
  have eq189 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X1) ◇ X2) = (((X3 ◇ X3) ◇ X1) ◇ X2) := superpose eq11 eq11 -- superposition 11,11
  have eq231 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq145 eq13 -- superposition 13,145
  have eq245 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X2 := superpose eq145 eq6 -- superposition 6,145
  have eq299 (X0 X1 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = (((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) := superpose eq12 eq19 -- superposition 19,12
  have eq331 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) = X3 := superpose eq19 eq8 -- superposition 8,19
  have eq343 (X0 X1 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) := superpose eq331 eq299 -- forward demodulation 299,331
  have eq347 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq245 eq343 -- forward demodulation 343,245
  have eq373 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X4) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X0)))) ◇ X4) := superpose eq9 eq189 -- superposition 189,9
  have eq380 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X2) = (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2) := superpose eq145 eq189 -- superposition 189,145
  have eq510 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ X2) = X3 := superpose eq189 eq6 -- superposition 6,189
  have eq534 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq189 eq7 -- superposition 7,189
  have eq626 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1))) ◇ X0) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)))) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1))) ◇ X0) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1))))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X4 ◇ X4) ◇ (X4 ◇ X2)))) ◇ X0) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)))) = X6 := superpose eq18 eq28 -- superposition 28,18
  have eq634 (X0 X1 X2 X3 X4 X5 : G) : (((((((((X3 ◇ X3) ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X3 ◇ X3) ◇ X1))) ◇ (((((X3 ◇ X3) ◇ X1) ◇ ((X3 ◇ X3) ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X3 ◇ X3) ◇ X1)))) ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X3 ◇ X3) ◇ X1))) = X5 := superpose eq189 eq28 -- superposition 28,189
  have eq685 (X1 X3 X4 X5 : G) : (X1 ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X3 ◇ X3) ◇ X1))) = X5 := superpose eq331 eq634 -- forward demodulation 634,331
  have eq688 (X0 X1 X2 X5 X6 : G) : ((X2 ◇ X0) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)))) = X6 := superpose eq373 eq626 -- forward demodulation 626,373
  have eq703 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq189 eq534 -- superposition 534,189
  have eq979 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq189 eq703 -- superposition 703,189
  have eq1751 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((((((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ X3) := superpose eq12 eq22 -- superposition 22,12
  have eq1794 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3) := superpose eq347 eq1751 -- forward demodulation 1751,347
  have eq1822 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3) := superpose eq380 eq1794 -- forward demodulation 1794,380
  have eq1833 (X0 X2 X3 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3) := superpose eq231 eq1822 -- forward demodulation 1822,231
  have eq1838 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq510 eq1833 -- forward demodulation 1833,510
  have eq2223 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((((((((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (((((((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ (X0 ◇ X0)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((((((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))))) ◇ X6) = X4 := superpose eq12 eq30 -- superposition 30,12
  have eq2279 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((((((((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)) ◇ ((((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0))) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)))) ◇ (((((((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)) ◇ ((((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0))) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0))))) ◇ (X0 ◇ X0)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((((((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)) ◇ ((((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0))) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)))))) ◇ X6) = X4 := superpose eq1838 eq2223 -- forward demodulation 2223,1838
  have eq2308 (X0 X2 X3 X4 X5 X6 : G) : ((((((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0))) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)))) ◇ ((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0))) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0))))) ◇ (X0 ◇ X0)) ◇ (((X5 ◇ X5) ◇ X6) ◇ ((((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0))) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (X0 ◇ X0)))))) ◇ X6) = X4 := superpose eq380 eq2279 -- forward demodulation 2279,380
  have eq2322 (X0 X2 X3 X4 X5 X6 : G) : (((((((X2 ◇ X2) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X2)) ◇ (((X2 ◇ X2) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X2))) ◇ (X0 ◇ X0)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X2 ◇ X2) ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X2)))) ◇ X6) = X4 := superpose eq510 eq2308 -- forward demodulation 2308,510
  have eq2328 (X0 X4 X5 X6 : G) : ((((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ (((X5 ◇ X5) ◇ X6) ◇ X4)) ◇ X6) = X4 := superpose eq331 eq2322 -- forward demodulation 2322,331
  have eq3888 (X0 X1 X2 : G) : (X2 ◇ X0) = ((X2 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq331 eq688 -- superposition 688,331
  have eq3925 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X5)) ◇ (X5 ◇ X4)))) ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq688 eq979 -- superposition 979,688
  have eq3930 (X1 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((((X4 ◇ X4) ◇ (X4 ◇ X5)) ◇ (X5 ◇ X4)) ◇ sK1) ◇ sK2))) := superpose eq510 eq3925 -- forward demodulation 3925,510
  have eq3947 (X1 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ ((((X4 ◇ X4) ◇ (X4 ◇ X5)) ◇ (X5 ◇ X4)) ◇ sK1))) := superpose eq3888 eq3930 -- forward demodulation 3930,3888
  have eq4032 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq2328 eq3947 -- superposition 3947,2328
  subsumption eq4032 eq685

theorem Equation42323216_implies_Equation157254554 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation157254554 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation157257366_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation157257366 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X3) ◇ X2)) ◇ X3) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X4) ◇ X3)))) ◇ X5) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ X0) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X1) = ((((X2 ◇ X2) ◇ X0) ◇ X1) ◇ (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X4))) ◇ X1)) := superpose eq6 eq9 -- superposition 9,6
  have eq11 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ X0)) := superpose eq6 eq9 -- superposition 9,6
  have eq14 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ X3) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((((((X0 ◇ X0) ◇ X3) ◇ X0) ◇ (((X0 ◇ X0) ◇ X3) ◇ X0)) ◇ X4) ◇ (((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ X0))) ◇ X0))) ◇ X4) := superpose eq9 eq6 -- superposition 6,9
  have eq16 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X5 ◇ X5) ◇ (X0 ◇ X0)) ◇ ((((((X0 ◇ X0) ◇ X2) ◇ X0) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ X3) ◇ (((X6 ◇ X6) ◇ (X2 ◇ (X0 ◇ X0))) ◇ X0))))) ◇ X4) = X3 := superpose eq9 eq8 -- superposition 8,9
  have eq22 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X3 ◇ X3) = ((((X1 ◇ X1) ◇ X2) ◇ X0) ◇ (((X0 ◇ X0) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X2)) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ X5))) ◇ (((X6 ◇ X6) ◇ (X7 ◇ (X3 ◇ X3))) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ X7)))) := superpose eq8 eq8 -- superposition 8,8
  have eq24 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X3) = ((((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X3))) ◇ X0) ◇ (((X0 ◇ X0) ◇ X2) ◇ (((X4 ◇ X4) ◇ (X5 ◇ (X3 ◇ X3))) ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X0) ◇ X5)))) := superpose eq8 eq6 -- superposition 6,8
  have eq25 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (((X4 ◇ X4) ◇ X7) ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X0 ◇ X0) ◇ X4) ◇ (((X5 ◇ X5) ◇ (X6 ◇ X3)) ◇ (((X3 ◇ X3) ◇ X0) ◇ X6)))))) ◇ X7) = X4 := superpose eq8 eq6 -- superposition 6,8
  have eq36 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ X0)) = X0 := superpose eq11 eq6 -- superposition 6,11
  have eq143 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq24 eq8 -- superposition 8,24
  have eq274 (X0 X1 : G) : (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0)) ◇ X1) = X0 := superpose eq143 eq6 -- superposition 6,143
  have eq277 (X0 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) := superpose eq143 eq9 -- superposition 9,143
  have eq297 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ X3) ◇ X2)) ◇ X3) := superpose eq143 eq6 -- superposition 6,143
  have eq329 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq143 eq277 -- forward demodulation 277,143
  have eq483 (X0 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ X0)) = X0 := superpose eq143 eq274 -- superposition 274,143
  have eq489 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X1) = ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3))) := superpose eq10 eq274 -- superposition 274,10
  have eq490 (X0 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) = X0 := superpose eq11 eq274 -- superposition 274,11
  have eq519 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq143 eq490 -- forward demodulation 490,143
  have eq541 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X0))) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0))) ◇ X3))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0))) := superpose eq10 eq14 -- superposition 14,10
  have eq562 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) := superpose eq14 eq10 -- superposition 10,14
  have eq590 (X0 X1 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq143 eq562 -- forward demodulation 562,143
  have eq599 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ X0))) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ X3))) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq143 eq541 -- forward demodulation 541,143
  have eq616 (X0 X1 X4 : G) : ((X0 ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq489 eq599 -- forward demodulation 599,489
  have eq625 (X0 X1 X4 : G) : ((X0 ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ X0))) ◇ (X0 ◇ X0)) := superpose eq329 eq616 -- forward demodulation 616,329
  have eq651 (X0 X1 : G) : ((X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0))) ◇ X1) = X0 := superpose eq519 eq6 -- superposition 6,519
  have eq1189 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq329 eq36 -- superposition 36,329
  have eq1193 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq143 eq1189 -- forward demodulation 1189,143
  have eq1206 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq519 eq1193 -- forward demodulation 1193,519
  have eq1214 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X0) ◇ (X0 ◇ X0)) := superpose eq329 eq1206 -- forward demodulation 1206,329
  have eq1517 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq519 eq483 -- superposition 483,519
  have eq1709 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ (X3 ◇ (X1 ◇ X1))) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) ◇ X3))) := superpose eq22 eq8 -- superposition 8,22
  have eq1816 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ (X3 ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X3))) := superpose eq143 eq1709 -- forward demodulation 1709,143
  have eq2146 (X0 X1 X2 X3 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ X1) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X1 ◇ X1)) ◇ X3))) ◇ X1)) := superpose eq1517 eq10 -- superposition 10,1517
  have eq2217 (X0 X1 X2 X3 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ X1) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) ◇ X3))) ◇ X1)) := superpose eq143 eq2146 -- forward demodulation 2146,143
  have eq2269 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) := superpose eq1816 eq2217 -- forward demodulation 2217,1816
  have eq2563 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ ((((((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ X0)) ◇ X1) ◇ (((X4 ◇ X4) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) ◇ (X0 ◇ X0))) ◇ X0))))) ◇ X2) = X1 := superpose eq11 eq16 -- superposition 16,11
  have eq2710 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ ((((((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ X0)) ◇ X1) ◇ (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0))))) ◇ X2) = X1 := superpose eq1214 eq2563 -- forward demodulation 2563,1214
  have eq2744 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ ((((((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0)) ◇ X1) ◇ (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0))))) ◇ X2) = X1 := superpose eq143 eq2710 -- forward demodulation 2710,143
  have eq2763 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0))))) ◇ X2) = X1 := superpose eq519 eq2744 -- forward demodulation 2744,519
  have eq2771 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0))))) ◇ X2) = X1 := superpose eq143 eq2763 -- forward demodulation 2763,143
  have eq4440 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)))))) := superpose eq11 eq1816 -- superposition 1816,11
  have eq4468 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X3)) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq1816 eq1816 -- superposition 1816,1816
  have eq4617 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ X4))) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ X3)) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) := superpose eq143 eq4468 -- forward demodulation 4468,143
  have eq4639 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))))) := superpose eq143 eq4440 -- forward demodulation 4440,143
  have eq4672 (X0 X1 X4 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X4 ◇ X4)) ◇ (X0 ◇ X0))) := superpose eq297 eq4617 -- forward demodulation 4617,297
  have eq4689 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq2269 eq4639 -- forward demodulation 4639,2269
  have eq4713 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq4672 eq4689 -- forward demodulation 4689,4672
  have eq4721 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq143 eq4713 -- forward demodulation 4713,143
  have eq4757 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) = X0 := superpose eq4721 eq6 -- superposition 6,4721
  have eq4813 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X1 ◇ X1)) = X0 := superpose eq4721 eq274 -- superposition 274,4721
  have eq4814 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) := superpose eq4721 eq590 -- superposition 590,4721
  have eq4888 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ (X0 ◇ X0))) ◇ X3) := superpose eq4721 eq6 -- superposition 6,4721
  have eq4895 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X0))) ◇ X3) := superpose eq143 eq4888 -- forward demodulation 4888,143
  have eq4918 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) := superpose eq4721 eq4814 -- forward demodulation 4814,4721
  have eq4919 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq519 eq4813 -- forward demodulation 4813,519
  have eq4956 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X0 := superpose eq143 eq4757 -- forward demodulation 4757,143
  have eq4972 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X0))) ◇ X3) := superpose eq4721 eq4895 -- forward demodulation 4895,4721
  have eq4981 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) := superpose eq143 eq4918 -- forward demodulation 4918,143
  have eq5010 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ (X0 ◇ X0)) = X0 := superpose eq4919 eq4956 -- forward demodulation 4956,4919
  have eq5022 (X1 X2 X3 : G) : (X2 ◇ X2) = (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3) := superpose eq4919 eq4972 -- forward demodulation 4972,4919
  have eq5028 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq4919 eq4981 -- forward demodulation 4981,4919
  have eq5049 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq4919 eq5010 -- forward demodulation 5010,4919
  have eq5062 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq4919 eq5028 -- forward demodulation 5028,4919
  have eq5095 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X1) = ((((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (X1 ◇ X1)) := superpose eq4721 eq625 -- superposition 625,4721
  have eq5116 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X1) = (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq4919 eq5095 -- forward demodulation 5095,4919
  have eq5129 (X1 X2 : G) : ((X1 ◇ X1) ◇ X1) = (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ X1) := superpose eq5049 eq5116 -- forward demodulation 5116,5049
  have eq5140 (X1 X2 : G) : ((X1 ◇ X1) ◇ X1) = ((X2 ◇ X2) ◇ X1) := superpose eq4721 eq5129 -- forward demodulation 5129,4721
  have eq5217 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ X1)) = X2 := superpose eq4919 eq6 -- superposition 6,4919
  have eq5401 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X2 ◇ X2) ◇ X1)) = X2 := superpose eq4721 eq5217 -- forward demodulation 5217,4721
  have eq5810 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X3 ◇ X3)) = X3 := superpose eq5062 eq6 -- superposition 6,5062
  have eq5822 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ (((X0 ◇ X0) ◇ X3) ◇ (((X6 ◇ X6) ◇ (X7 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X7)))))) ◇ X4) = X3 := superpose eq5062 eq25 -- superposition 25,5062
  have eq5830 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq5062 eq7 -- superposition 7,5062
  have eq5886 (X0 X1 X2 : G) : ((X1 ◇ (((X0 ◇ X0) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2) = X1 := superpose eq5062 eq651 -- superposition 651,5062
  have eq5898 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X3) ◇ X2)) ◇ X3) = X2 := superpose eq5062 eq6 -- superposition 6,5062
  have eq5920 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X3) ◇ X2)) ◇ X3) = X2 := superpose eq4721 eq5898 -- forward demodulation 5898,4721
  have eq5922 (X0 X1 X2 : G) : ((X1 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X2) = X1 := superpose eq4919 eq5886 -- forward demodulation 5886,4919
  have eq5947 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X4) ◇ (((X5 ◇ X5) ◇ X2) ◇ (((X0 ◇ X0) ◇ X3) ◇ (((X6 ◇ X6) ◇ (X7 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X7)))))) ◇ X4) = X3 := superpose eq4721 eq5822 -- forward demodulation 5822,4721
  have eq5957 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X2)) = X3 := superpose eq4919 eq5810 -- forward demodulation 5810,4919
  have eq6095 (X0 X2 X3 X5 X6 X7 : G) : (((X5 ◇ X5) ◇ X2) ◇ (((X0 ◇ X0) ◇ X3) ◇ (((X6 ◇ X6) ◇ (X7 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X7)))) = X3 := superpose eq5920 eq5947 -- forward demodulation 5947,5920
  have eq6186 (X0 X2 X3 X5 : G) : (((X5 ◇ X5) ◇ X2) ◇ (((X0 ◇ X0) ◇ X3) ◇ X2)) = X3 := superpose eq5957 eq6095 -- forward demodulation 6095,5957
  have eq7123 (X0 X1 X2 : G) : ((X1 ◇ (X0 ◇ (X1 ◇ X1))) ◇ ((X2 ◇ X2) ◇ X0)) = X1 := superpose eq5049 eq651 -- superposition 651,5049
  have eq7174 (X0 X1 X2 : G) : ((X1 ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) = X1 := superpose eq4919 eq7123 -- forward demodulation 7123,4919
  have eq7567 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq5140 eq5830 -- superposition 5830,5140
  have eq7960 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq5062 eq7567 -- superposition 7567,5062
  have eq10947 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0)) := superpose eq274 eq5922 -- superposition 5922,274
  have eq10948 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ X3) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (((X5 ◇ X5) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X1))))) := superpose eq2771 eq5922 -- superposition 5922,2771
  have eq11151 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X3) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ X1))))) := superpose eq5022 eq10948 -- forward demodulation 10948,5022
  have eq11152 (X0 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X0)) := superpose eq5049 eq10947 -- forward demodulation 10947,5049
  have eq11213 (X0 X1 X2 X3 : G) : (X0 ◇ X3) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X0)) := superpose eq6186 eq11151 -- forward demodulation 11151,6186
  have eq11254 (X0 X1 X3 : G) : (X0 ◇ X3) = ((X1 ◇ X1) ◇ (X3 ◇ X0)) := superpose eq5049 eq11213 -- forward demodulation 11213,5049
  have eq12617 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X1))) := superpose eq5922 eq11152 -- superposition 11152,5922
  have eq15116 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3)) ◇ X0) ◇ (X2 ◇ X0)) = X3 := superpose eq5401 eq6 -- superposition 6,5401
  have eq15166 (X0 X2 X3 : G) : (((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X0) ◇ (X2 ◇ X0)) = X3 := superpose eq11254 eq15116 -- forward demodulation 15116,11254
  have eq20043 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X0 ◇ X2) ◇ (X1 ◇ X2)) := superpose eq7174 eq15166 -- superposition 15166,7174
  have eq20550 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq20043 eq7960 -- superposition 7960,20043
  have eq20681 (X0 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq12617 eq20550 -- forward demodulation 20550,12617
  subsumption eq20681 eq5049

theorem Equation42323216_implies_Equation157257366 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation157257366 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation157258264_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation157258264 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X2)) ◇ X3) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ X0) ◇ ((((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (((X3 ◇ X3) ◇ X4) ◇ X3))) ◇ X5) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (((X3 ◇ X3) ◇ X4) ◇ X3)))) ◇ X5) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 : G) : (X0 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) = X0 := superpose eq6 eq9 -- superposition 9,6
  have eq11 (X0 X1 X2 X3 X4 : G) : (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X3) = ((((X1 ◇ X1) ◇ X0) ◇ ((((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X3) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X3)) ◇ X4) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X3))) ◇ X4) := superpose eq9 eq6 -- superposition 6,9
  have eq16 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X5 ◇ X5) ◇ (X6 ◇ (X4 ◇ X4))) ◇ (((X6 ◇ X6) ◇ X0) ◇ X6)) ◇ (((X5 ◇ X5) ◇ (X6 ◇ (X4 ◇ X4))) ◇ (((X6 ◇ X6) ◇ X0) ◇ X6))) ◇ (X4 ◇ X4)) ◇ (((X5 ◇ X5) ◇ (X6 ◇ (X4 ◇ X4))) ◇ (((X6 ◇ X6) ◇ X0) ◇ X6))) = ((((X1 ◇ X1) ◇ X2) ◇ ((((((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X2)) ◇ X0) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X2)) ◇ X0)) ◇ X7) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X2)) ◇ X0))) ◇ X7) := superpose eq8 eq8 -- superposition 8,8
  have eq17 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X0) ◇ ((((((X4 ◇ X4) ◇ (X5 ◇ (X2 ◇ X2))) ◇ (((X5 ◇ X5) ◇ X0) ◇ X5)) ◇ (((X4 ◇ X4) ◇ (X5 ◇ (X2 ◇ X2))) ◇ (((X5 ◇ X5) ◇ X0) ◇ X5))) ◇ (X2 ◇ X2)) ◇ (((X4 ◇ X4) ◇ (X5 ◇ (X2 ◇ X2))) ◇ (((X5 ◇ X5) ◇ X0) ◇ X5)))) = X3 := superpose eq8 eq6 -- superposition 6,8
  have eq27 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = X2 := superpose eq10 eq6 -- superposition 6,10
  have eq29 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ X2) := superpose eq10 eq6 -- superposition 6,10
  have eq53 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) := superpose eq9 eq29 -- superposition 29,9
  have eq54 (X0 X1 X2 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X1)) ◇ X2)) = X1 := superpose eq29 eq10 -- superposition 10,29
  have eq114 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ X3) ◇ (((((X0 ◇ X0) ◇ (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ X3) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ ((X0 ◇ X0) ◇ (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ X3) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ X3) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))))) = X2 := superpose eq10 eq17 -- superposition 17,10
  have eq123 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq17 eq8 -- superposition 8,17
  have eq145 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ X3) ◇ (((((X0 ◇ X0) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ ((X0 ◇ X0) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))))) = X2 := superpose eq123 eq114 -- forward demodulation 114,123
  have eq164 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ X3) ◇ (((((X0 ◇ X0) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) = X2 := superpose eq123 eq145 -- forward demodulation 145,123
  have eq174 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X3) ◇ (((((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3) ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X3) ◇ (X0 ◇ X0))))) = X2 := superpose eq123 eq164 -- forward demodulation 164,123
  have eq178 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X3) ◇ (((((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X0 ◇ X0))))) = X2 := superpose eq123 eq174 -- forward demodulation 174,123
  have eq186 (X0 X1 : G) : (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0)) ◇ X1) = X0 := superpose eq123 eq6 -- superposition 6,123
  have eq189 (X0 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) := superpose eq123 eq9 -- superposition 9,123
  have eq190 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ X2) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq123 eq29 -- superposition 29,123
  have eq191 (X0 : G) : (X0 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) = X0 := superpose eq123 eq10 -- superposition 10,123
  have eq192 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X2 := superpose eq123 eq9 -- superposition 9,123
  have eq197 (X0 X1 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq123 eq9 -- superposition 9,123
  have eq202 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0))) ◇ X1) := superpose eq123 eq29 -- superposition 29,123
  have eq203 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq123 eq29 -- superposition 29,123
  have eq228 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq123 eq203 -- forward demodulation 203,123
  have eq229 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0))) ◇ X1) := superpose eq53 eq202 -- forward demodulation 202,53
  have eq232 (X0 : G) : (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq123 eq191 -- forward demodulation 191,123
  have eq233 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X1 ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ X2) := superpose eq123 eq190 -- forward demodulation 190,123
  have eq234 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq123 eq189 -- forward demodulation 189,123
  have eq244 (X0 X1 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq123 eq228 -- forward demodulation 228,123
  have eq245 (X0 X1 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0))) ◇ X1) := superpose eq123 eq229 -- forward demodulation 229,123
  have eq246 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq123 eq232 -- forward demodulation 232,123
  have eq247 (X0 X1 X2 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ X0) ◇ (((X0 ◇ X0) ◇ X2) ◇ X0)) ◇ X2) := superpose eq123 eq233 -- forward demodulation 233,123
  have eq286 (X0 X1 X2 X3 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X2))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X2))) = ((((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq29 eq16 -- superposition 16,29
  have eq303 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X4)) ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X4))) ◇ (X1 ◇ X1)) ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X4))) = ((((X5 ◇ X5) ◇ (X1 ◇ X1)) ◇ (((((((X0 ◇ X0) ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X1)) ◇ X2) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X1)) ◇ X2)) ◇ X6) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ X1)) ◇ X2))) ◇ X6) := superpose eq29 eq16 -- superposition 16,29
  have eq321 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X6 ◇ X6) ◇ ((X3 ◇ X3) ◇ X7)) ◇ X4) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4)) ◇ X5) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4))) ◇ X5)) = X7 := superpose eq16 eq17 -- superposition 17,16
  have eq324 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X0 ◇ X0) ◇ X1) ◇ ((((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1)) ◇ (X4 ◇ (X3 ◇ X3))) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1)) ◇ (X4 ◇ (X3 ◇ X3)))) ◇ X5) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1)) ◇ (X4 ◇ (X3 ◇ X3))))) ◇ X5) ◇ ((((X4 ◇ X4) ◇ X6) ◇ X4) ◇ (X3 ◇ X3))) = X6 := superpose eq16 eq8 -- superposition 8,16
  have eq326 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X6 ◇ X6) ◇ (X3 ◇ X3)) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4)) ◇ X5) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X1)) ◇ X4))) ◇ X5)) ◇ (X3 ◇ X3)) = X4 := superpose eq16 eq8 -- superposition 8,16
  have eq342 (X0 X1 X2 X3 : G) : ((((((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ (X2 ◇ X2))) ◇ X1)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ (X2 ◇ X2))) ◇ X1))) ◇ (X2 ◇ X2)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ (X2 ◇ X2))) ◇ X1))) = X3 := superpose eq16 eq8 -- superposition 8,16
  have eq346 (X0 X1 X2 X3 : G) : ((((((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X2 ◇ X2))) ◇ X1)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X2 ◇ X2))) ◇ X1))) ◇ (X2 ◇ X2)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X2))) ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X2 ◇ X2))) ◇ X1))) = X3 := superpose eq123 eq342 -- forward demodulation 342,123
  have eq367 (X1 X3 X4 X5 X6 : G) : ((((((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X4)) ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X4))) ◇ (X1 ◇ X1)) ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X4))) = ((((X5 ◇ X5) ◇ (X1 ◇ X1)) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X6) ◇ (X1 ◇ X1))) ◇ X6) := superpose eq247 eq303 -- forward demodulation 303,247
  have eq378 (X0 X1 X2 X3 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X2))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X2))) = ((((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0)) := superpose eq123 eq286 -- forward demodulation 286,123
  have eq404 (X1 X3 X4 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((((((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X4)) ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X4))) ◇ (X1 ◇ X1)) ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X4))) := superpose eq247 eq367 -- forward demodulation 367,247
  have eq411 (X0 X1 X2 X3 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X2))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X2))) = ((((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) := superpose eq197 eq378 -- forward demodulation 378,197
  have eq426 (X1 X3 X4 : G) : (X1 ◇ X1) = ((((((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X4)) ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X4))) ◇ (X1 ◇ X1)) ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X4))) := superpose eq123 eq404 -- forward demodulation 404,123
  have eq433 (X0 X1 X2 X3 : G) : ((((((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X2)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X2))) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X0))) ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ X2))) = ((((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq123 eq411 -- forward demodulation 411,123
  have eq443 (X0 X3 : G) : (X0 ◇ X0) = ((((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq426 eq433 -- forward demodulation 433,426
  have eq634 (X0 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ X0)) = X0 := superpose eq123 eq186 -- superposition 186,123
  have eq648 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ X0) ◇ X0) = ((((X1 ◇ X1) ◇ X2) ◇ ((((((X3 ◇ X3) ◇ (X0 ◇ X2)) ◇ X0) ◇ (((X3 ◇ X3) ◇ (X0 ◇ X2)) ◇ X0)) ◇ X4) ◇ (((X3 ◇ X3) ◇ (X0 ◇ X2)) ◇ X0))) ◇ X4) := superpose eq186 eq8 -- superposition 8,186
  have eq881 (X0 : G) : ((X0 ◇ X0) ◇ X0) = (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0)) := superpose eq234 eq246 -- superposition 246,234
  have eq1636 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq234 eq881 -- superposition 881,234
  have eq1659 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq634 eq1636 -- forward demodulation 1636,634
  have eq2056 (X0 X1 : G) : ((X0 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ (X0 ◇ X0))) ◇ X1) = X0 := superpose eq1659 eq6 -- superposition 6,1659
  have eq2106 (X0 X1 : G) : ((X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0))) ◇ X1) = X0 := superpose eq123 eq2056 -- forward demodulation 2056,123
  have eq2202 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0))) = X2 := superpose eq186 eq178 -- superposition 178,186
  have eq2274 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) = X2 := superpose eq244 eq2202 -- forward demodulation 2202,244
  have eq2334 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) ◇ X0) = X2 := superpose eq1659 eq2274 -- forward demodulation 2274,1659
  have eq2374 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) = X2 := superpose eq123 eq2334 -- forward demodulation 2334,123
  have eq3034 (X0 X1 X2 : G) : ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0) ◇ (X2 ◇ X2)) = ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X0) ◇ (X2 ◇ X2)) := superpose eq8 eq326 -- superposition 326,8
  have eq3044 (X0 X1 X2 : G) : (((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ X2)) = ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ X0) ◇ (X2 ◇ X2)) := superpose eq123 eq3034 -- forward demodulation 3034,123
  have eq4814 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X2) ◇ ((((((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X0 ◇ X0)) ◇ (((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X0 ◇ X0))) ◇ X4) ◇ (((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X0 ◇ X0)))) ◇ X4) ◇ ((((X0 ◇ X0) ◇ X5) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) = X5 := superpose eq123 eq324 -- superposition 324,123
  have eq4884 (X0 X5 : G) : (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ X5) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) = X5 := superpose eq648 eq4814 -- forward demodulation 4814,648
  have eq4894 (X0 X5 : G) : ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ X5) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) = X5 := superpose eq443 eq4884 -- forward demodulation 4884,443
  have eq5620 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X2 ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X2 := superpose eq346 eq326 -- superposition 326,346
  have eq5636 (X0 X2 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X2 ◇ (X0 ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X2 := superpose eq3044 eq5620 -- forward demodulation 5620,3044
  have eq5641 (X0 X2 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X2 ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0)) = X2 := superpose eq123 eq5636 -- forward demodulation 5636,123
  have eq5656 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0))) = (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) ◇ (X1 ◇ X1)) := superpose eq245 eq5641 -- superposition 5641,245
  have eq5662 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq54 eq5641 -- superposition 5641,54
  have eq5683 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq443 eq5662 -- forward demodulation 5662,443
  have eq5696 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq123 eq5683 -- forward demodulation 5683,123
  have eq5705 (X0 X1 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq123 eq5696 -- forward demodulation 5696,123
  have eq5797 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) := superpose eq5705 eq5641 -- superposition 5641,5705
  have eq5801 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq5656 eq5797 -- forward demodulation 5797,5656
  have eq5841 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq5705 eq5801 -- forward demodulation 5801,5705
  have eq5858 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq123 eq5841 -- forward demodulation 5841,123
  have eq6240 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) ◇ ((((X4 ◇ X4) ◇ (X2 ◇ X2)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X5) ◇ (X0 ◇ X0))) ◇ X5)) = X3 := superpose eq5858 eq321 -- superposition 321,5858
  have eq6252 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) = X2 := superpose eq5858 eq27 -- superposition 27,5858
  have eq6282 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X1) = ((((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ ((((((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ X1) ◇ (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ X1)) ◇ X4) ◇ (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ X1))) ◇ X4) := superpose eq5858 eq11 -- superposition 11,5858
  have eq6295 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ ((((((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ X5) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ X5)) ◇ X6) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ X5))) ◇ X6)) ◇ (X2 ◇ X2)) = X5 := superpose eq5858 eq326 -- superposition 326,5858
  have eq6297 (X0 X1 : G) : ((X1 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X0)) = X1 := superpose eq5858 eq2106 -- superposition 2106,5858
  have eq6299 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) := superpose eq5858 eq4894 -- superposition 4894,5858
  have eq6361 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ (X2 ◇ X2))) ◇ X3) := superpose eq5858 eq6 -- superposition 6,5858
  have eq6366 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X2 ◇ X2))) ◇ X3) := superpose eq3044 eq6361 -- forward demodulation 6361,3044
  have eq6393 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq5705 eq6299 -- forward demodulation 6299,5705
  have eq6395 (X0 X1 : G) : ((X1 ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) = X1 := superpose eq5858 eq6297 -- forward demodulation 6297,5858
  have eq6397 (X0 X2 X3 X4 X5 X6 : G) : (((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ ((((((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ X5) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ X5)) ◇ X6) ◇ (((X4 ◇ X4) ◇ (X0 ◇ X0)) ◇ X5))) ◇ X6)) ◇ (X2 ◇ X2)) = X5 := superpose eq3044 eq6295 -- forward demodulation 6295,3044
  have eq6408 (X0 X1 X2 X4 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X1) = ((((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X4) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X4) := superpose eq5858 eq6282 -- forward demodulation 6282,5858
  have eq6421 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) = X2 := superpose eq3044 eq6252 -- forward demodulation 6252,3044
  have eq6428 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) ◇ ((((X4 ◇ X4) ◇ (X2 ◇ X2)) ◇ (((X0 ◇ X0) ◇ X5) ◇ (X0 ◇ X0))) ◇ X5)) = X3 := superpose eq3044 eq6240 -- forward demodulation 6240,3044
  have eq6458 (X0 X2 X3 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X2 ◇ X2))) ◇ X3) := superpose eq5858 eq6366 -- forward demodulation 6366,5858
  have eq6465 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq5858 eq6393 -- forward demodulation 6393,5858
  have eq6466 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq246 eq6395 -- forward demodulation 6395,246
  have eq6468 (X0 X2 X3 X5 X6 : G) : (((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ (((((X0 ◇ X0) ◇ X5) ◇ ((X0 ◇ X0) ◇ X5)) ◇ X6) ◇ ((X0 ◇ X0) ◇ X5))) ◇ X6)) ◇ (X2 ◇ X2)) = X5 := superpose eq5858 eq6397 -- forward demodulation 6397,5858
  have eq6476 (X0 X1 X4 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X1) = (((X0 ◇ X0) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X4) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X4) := superpose eq5858 eq6408 -- forward demodulation 6408,5858
  have eq6485 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) = X2 := superpose eq5656 eq6421 -- forward demodulation 6421,5656
  have eq6488 (X0 X1 X2 X3 X5 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X5) ◇ (X0 ◇ X0))) ◇ X5)) = X3 := superpose eq5858 eq6428 -- forward demodulation 6428,5858
  have eq6507 (X0 X2 X3 X5 X6 : G) : ((X2 ◇ X2) ◇ ((((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ (((((X0 ◇ X0) ◇ X5) ◇ ((X0 ◇ X0) ◇ X5)) ◇ X6) ◇ ((X0 ◇ X0) ◇ X5))) ◇ X6)) = X5 := superpose eq6466 eq6468 -- forward demodulation 6468,6466
  have eq6510 (X0 X1 X4 : G) : ((X1 ◇ X1) ◇ X1) = (((X0 ◇ X0) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X4) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X4) := superpose eq123 eq6476 -- forward demodulation 6476,123
  have eq6516 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X2 := superpose eq5705 eq6485 -- forward demodulation 6485,5705
  have eq6519 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X2)) = X3 := superpose eq6458 eq6488 -- forward demodulation 6488,6458
  have eq6530 (X0 X2 X5 X6 : G) : ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (((((X0 ◇ X0) ◇ X5) ◇ ((X0 ◇ X0) ◇ X5)) ◇ X6) ◇ ((X0 ◇ X0) ◇ X5))) ◇ X6)) = X5 := superpose eq5858 eq6507 -- forward demodulation 6507,5858
  have eq6533 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X0)) = X2 := superpose eq6466 eq6516 -- forward demodulation 6516,6466
  have eq6536 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq6466 eq6519 -- forward demodulation 6519,6466
  have eq6540 (X2 X5 : G) : ((X2 ◇ X2) ◇ ((X5 ◇ X5) ◇ X5)) = X5 := superpose eq6510 eq6530 -- forward demodulation 6530,6510
  have eq6545 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) = X3 := superpose eq6466 eq6536 -- forward demodulation 6536,6466
  have eq6748 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X1)) ◇ X2) = X1 := superpose eq6465 eq6 -- superposition 6,6465
  have eq6753 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X1) = ((((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3) := superpose eq6465 eq11 -- superposition 11,6465
  have eq6777 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq6465 eq7 -- superposition 7,6465
  have eq6790 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X3)) ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = X3 := superpose eq6465 eq192 -- superposition 192,6465
  have eq6818 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X3)) ◇ ((X0 ◇ X0) ◇ X2)) ◇ X2) = X3 := superpose eq6465 eq2374 -- superposition 2374,6465
  have eq6834 (X0 X2 X3 : G) : ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X2) = X3 := superpose eq6545 eq6818 -- forward demodulation 6818,6545
  have eq6840 (X0 X2 X3 : G) : ((X3 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = X3 := superpose eq6545 eq6790 -- forward demodulation 6790,6545
  have eq6863 (X0 X1 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X1) = (((X1 ◇ X1) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1))) ◇ X3) := superpose eq5858 eq6753 -- forward demodulation 6753,5858
  have eq6992 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X1) := superpose eq6748 eq6863 -- forward demodulation 6863,6748
  have eq7068 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = ((X0 ◇ X0) ◇ X1) := superpose eq123 eq6992 -- forward demodulation 6992,123
  have eq7829 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ X2) ◇ X0) := superpose eq6545 eq6540 -- superposition 6540,6545
  have eq8087 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0)) := superpose eq186 eq6834 -- superposition 6834,186
  have eq8174 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq6834 eq6777 -- superposition 6777,6834
  have eq8181 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq7068 eq8174 -- forward demodulation 8174,7068
  have eq8215 (X0 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X0)) := superpose eq6545 eq8087 -- forward demodulation 8087,6545
  have eq8293 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq6465 eq8181 -- superposition 8181,6465
  have eq10139 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X1))) := superpose eq6834 eq8215 -- superposition 8215,6834
  have eq10203 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X2 ◇ X2) ◇ (X1 ◇ X0)) := superpose eq8215 eq7829 -- superposition 7829,8215
  have eq12075 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3)) ◇ X0) ◇ (X2 ◇ X0)) = X3 := superpose eq6533 eq6 -- superposition 6,6533
  have eq12137 (X0 X2 X3 : G) : (((X3 ◇ ((X2 ◇ X2) ◇ X2)) ◇ X0) ◇ (X2 ◇ X0)) = X3 := superpose eq10203 eq12075 -- forward demodulation 12075,10203
  have eq15383 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X0 ◇ X2) ◇ (X1 ◇ X2)) := superpose eq6840 eq12137 -- superposition 12137,6840
  have eq15906 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq15383 eq8293 -- superposition 8293,15383
  have eq16058 (X0 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq10139 eq15906 -- forward demodulation 15906,10139
  subsumption eq16058 eq6545

theorem Equation42323216_implies_Equation157258264 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation157258264 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation42323216_implies_Equation149948457
#print axioms HNAllLaws.Equation149948639_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation149948639
#print axioms HNAllLaws.Equation42323216_implies_Equation149955111
#print axioms HNAllLaws.Equation149955500_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation149955500
#print axioms HNAllLaws.Equation149955907_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation149955907
#print axioms HNAllLaws.Equation42323216_implies_Equation149955913
#print axioms HNAllLaws.Equation149955925_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation149955925
#print axioms HNAllLaws.Equation157254554_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation157254554
#print axioms HNAllLaws.Equation157257366_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation157257366
#print axioms HNAllLaws.Equation157258264_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation157258264
