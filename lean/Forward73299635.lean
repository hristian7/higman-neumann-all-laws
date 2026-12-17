import equational_theories.HNAllLaws.Laws
import equational_theories.Superposition
import Mathlib.Tactic.ByContra

namespace HNAllLaws

theorem Equation73299635_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73299635 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X3) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((((((X2 ◇ X3) ◇ X3) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X3)) ◇ (X4 ◇ X4)) ◇ (X4 ◇ X4)) ◇ ((X5 ◇ X0) ◇ (X4 ◇ X4)))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = ((X1 ◇ X1) ◇ (((((X0 ◇ (X2 ◇ X3)) ◇ X2) ◇ ((X3 ◇ X2) ◇ X2)) ◇ ((X3 ◇ X2) ◇ X2)) ◇ (X0 ◇ ((X3 ◇ X2) ◇ X2)))) := superpose eq6 eq6 -- superposition 6,6
  have eq31 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X0)) ◇ X1)) ◇ (((X3 ◇ X4) ◇ X4) ◇ ((X5 ◇ (X4 ◇ X3)) ◇ X4))) = X5 := superpose eq10 eq6 -- superposition 6,10
  have eq102 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq11 eq11 -- superposition 11,11
  have eq108 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (((((X1 ◇ (X2 ◇ X3)) ◇ X2) ◇ ((X3 ◇ X2) ◇ X2)) ◇ ((X3 ◇ X2) ◇ X2)) ◇ (X1 ◇ ((X3 ◇ X2) ◇ X2)))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (((((X1 ◇ (X2 ◇ X3)) ◇ X2) ◇ ((X3 ◇ X2) ◇ X2)) ◇ ((X3 ◇ X2) ◇ X2)) ◇ (X1 ◇ ((X3 ◇ X2) ◇ X2)))) ◇ sK1) ◇ sK2))) := superpose eq11 eq7 -- superposition 7,11
  have eq172 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq11 eq108 -- superposition 108,11
  have eq218 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (((X1 ◇ X2) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X2 ◇ X1)) ◇ X2)) := superpose eq102 eq10 -- superposition 10,102
  have eq246 (X0 X1 X2 X3 : G) : (X3 ◇ X2) = ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3))) := superpose eq102 eq6 -- superposition 6,102
  have eq298 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X2 ◇ X2) ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) := superpose eq102 eq218 -- superposition 218,102
  have eq342 (X0 X1 X4 : G) : (X4 ◇ X4) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq218 eq6 -- superposition 6,218
  have eq347 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X2) ◇ X2) = ((X1 ◇ X1) ◇ (((X2 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X4))) ◇ ((X3 ◇ X3) ◇ (X2 ◇ X4))) ◇ ((X0 ◇ X0) ◇ ((X3 ◇ X3) ◇ (X2 ◇ X4))))) := superpose eq218 eq6 -- superposition 6,218
  have eq362 (X2 X3 X4 : G) : ((X4 ◇ X2) ◇ X2) = (((X3 ◇ X3) ◇ (X2 ◇ X4)) ◇ X2) := superpose eq246 eq347 -- forward demodulation 347,246
  have eq466 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X2 ◇ X1)) ◇ X2)) ◇ ((X0 ◇ X0) ◇ ((X5 ◇ ((X4 ◇ X4) ◇ (X4 ◇ X4))) ◇ (X4 ◇ X4)))) = X5 := superpose eq342 eq31 -- superposition 31,342
  have eq500 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X2) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X2 ◇ X1)) ◇ X2)) ◇ ((((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ (X5 ◇ X5)) ◇ ((X6 ◇ (X0 ◇ X0)) ◇ (X5 ◇ X5)))) = X6 := superpose eq342 eq31 -- superposition 31,342
  have eq624 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ X2) = ((X1 ◇ X1) ◇ (((X2 ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X0) ◇ (X3 ◇ X3)))) := superpose eq298 eq6 -- superposition 6,298
  have eq655 (X2 X3 : G) : ((X2 ◇ X2) ◇ X2) = ((X3 ◇ X3) ◇ X2) := superpose eq246 eq624 -- forward demodulation 624,246
  have eq711 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X1)) = (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) := superpose eq342 eq655 -- superposition 655,342
  have eq718 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X3 ◇ (X1 ◇ X1)) ◇ X1))) = X3 := superpose eq655 eq6 -- superposition 6,655
  have eq775 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq655 eq172 -- superposition 172,655
  have eq826 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X2) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X2 ◇ X1)) ◇ X2)) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ ((X6 ◇ (X0 ◇ X0)) ◇ (X5 ◇ X5)))) = X6 := superpose eq711 eq500 -- backward demodulation 500,711
  have eq1188 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X6 ◇ X6) ◇ (X1 ◇ X0)) = ((X2 ◇ X2) ◇ ((((((X3 ◇ X4) ◇ X4) ◇ ((X1 ◇ (X4 ◇ X3)) ◇ X4)) ◇ (X5 ◇ X5)) ◇ (X5 ◇ X5)) ◇ (((X0 ◇ X1) ◇ X1) ◇ (X5 ◇ X5)))) := superpose eq362 eq10 -- superposition 10,362
  have eq1203 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ ((X1 ◇ X2) ◇ X0)) = ((X3 ◇ X3) ◇ (((X2 ◇ X1) ◇ X1) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (X1 ◇ X2)) ◇ X1))) := superpose eq362 eq6 -- superposition 6,362
  have eq1206 (X0 X1 X2 X4 : G) : (X0 ◇ (X1 ◇ X2)) = ((X4 ◇ X4) ◇ ((X1 ◇ X2) ◇ X0)) := superpose eq6 eq1203 -- forward demodulation 1203,6
  have eq1208 (X0 X1 X6 : G) : (X0 ◇ X1) = ((X6 ◇ X6) ◇ (X1 ◇ X0)) := superpose eq10 eq1188 -- forward demodulation 1188,10
  have eq1362 (X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X2 ◇ X1)) ◇ X2)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ ((X4 ◇ X4) ◇ (X4 ◇ X4))))) = X5 := superpose eq1206 eq466 -- backward demodulation 466,1206
  have eq1481 (X1 X2 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X2 ◇ X2)) := superpose eq1208 eq711 -- backward demodulation 711,1208
  have eq1484 (X0 X1 X2 X3 X5 X6 : G) : ((((X1 ◇ X2) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X2 ◇ X1)) ◇ X2)) ◇ ((X5 ◇ X5) ◇ ((X6 ◇ (X0 ◇ X0)) ◇ (X5 ◇ X5)))) = X6 := superpose eq1208 eq826 -- backward demodulation 826,1208
  have eq1573 (X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ X2) ◇ (((X3 ◇ X3) ◇ (X2 ◇ X1)) ◇ X2)) ◇ ((X4 ◇ X4) ◇ (X5 ◇ (X4 ◇ X4)))) = X5 := superpose eq1481 eq1362 -- backward demodulation 1362,1481
  have eq1650 (X0 X6 : G) : (X6 ◇ (X0 ◇ X0)) = X6 := superpose eq1573 eq1484 -- backward demodulation 1484,1573
  have eq1675 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X3 ◇ X1))) = X3 := superpose eq1650 eq718 -- backward demodulation 718,1650
  have eq2402 (X0 X1 X2 : G) : (((X0 ◇ (X1 ◇ X2)) ◇ X1) ◇ ((X2 ◇ X1) ◇ X1)) = X0 := superpose eq1208 eq6 -- superposition 6,1208
  have eq3779 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) = X0 := superpose eq1675 eq1208 -- superposition 1208,1675
  have eq4100 (X0 X1 X2 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X1 := superpose eq3779 eq3779 -- superposition 3779,3779
  have eq4101 (X0 X1 X2 : G) : ((X2 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X2 := superpose eq1208 eq3779 -- superposition 3779,1208
  have eq4362 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ X0) = (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X1))) := superpose eq4100 eq1208 -- superposition 1208,4100
  have eq4499 (X0 X1 X2 X3 : G) : ((X1 ◇ ((X2 ◇ X3) ◇ (X0 ◇ (X3 ◇ X2)))) ◇ X0) = X1 := superpose eq4101 eq4101 -- superposition 4101,4101
  have eq4842 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ X2)) = ((X0 ◇ X2) ◇ ((X1 ◇ X2) ◇ X2)) := superpose eq4101 eq2402 -- superposition 2402,4101
  have eq9043 (X0 X1 X2 X3 : G) : (X2 ◇ X1) = (X0 ◇ ((X1 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq4362 eq4101 -- superposition 4101,4362
  have eq14274 (X0 X1 X4 : G) : (X1 ◇ X0) = ((X1 ◇ X4) ◇ (X0 ◇ X4)) := superpose eq4499 eq4842 -- superposition 4842,4499
  have eq14677 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq14274 eq775 -- backward demodulation 775,14274
  have eq14733 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq9043 eq14677 -- forward demodulation 14677,9043
  subsumption eq14733 eq1650


end HNAllLaws

#print axioms HNAllLaws.Equation73299635_implies_Equation42323216
