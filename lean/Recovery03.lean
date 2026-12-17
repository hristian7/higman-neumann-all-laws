import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

set_option maxHeartbeats 1500000 in
theorem Equation90252914_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation90252914 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X1)) ◇ X1)) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ ((X1 ◇ X2) ◇ X1)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X1)) ◇ X1) ◇ ((X1 ◇ X2) ◇ X1))) ◇ ((X1 ◇ X2) ◇ X1))) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq10 (X0 X1 X2 : G) : (((X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1))) ◇ X1) ◇ (X0 ◇ X1)) = X1 := superpose eq6 eq6 -- superposition 6,6
    have eq16 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ ((((X3 ◇ X3) ◇ X4) ◇ (((((X5 ◇ X5) ◇ ((X0 ◇ (((X1 ◇ X1) ◇ (X0 ◇ X2)) ◇ (X0 ◇ X0))) ◇ X0)) ◇ (X2 ◇ X0)) ◇ X0) ◇ ((X0 ◇ X2) ◇ X0))) ◇ ((X0 ◇ X2) ◇ X0))) = X4 := superpose eq10 eq8 -- superposition 8,10
    have eq29 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X5 ◇ X5) ◇ X0) ◇ (((((X6 ◇ X6) ◇ ((X3 ◇ X4) ◇ X3)) ◇ (X4 ◇ X3)) ◇ X3) ◇ ((X3 ◇ X4) ◇ X3))) ◇ ((X3 ◇ X4) ◇ X3)) = (((X1 ◇ X2) ◇ X1) ◇ ((X0 ◇ (X2 ◇ X1)) ◇ X1)) := superpose eq8 eq6 -- superposition 6,8
    have eq314 (X0 X1 X2 X3 X4 : G) : ((((X3 ◇ X4) ◇ X3) ◇ ((X3 ◇ X4) ◇ X3)) ◇ (((X0 ◇ X1) ◇ X0) ◇ ((X2 ◇ (X1 ◇ X0)) ◇ X0))) = X2 := superpose eq29 eq8 -- superposition 8,29
    have eq647 (X0 X1 X6 X7 X8 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (((X6 ◇ X7) ◇ X6) ◇ ((X8 ◇ (X7 ◇ X6)) ◇ X6))) = X8 := superpose eq16 eq314 -- superposition 314,16
    have eq704 (X0 X1 X2 X5 : G) : ((X5 ◇ X5) ◇ X0) = ((((X1 ◇ X2) ◇ X1) ◇ ((X1 ◇ X2) ◇ X1)) ◇ X0) := superpose eq6 eq314 -- superposition 314,6
    have eq846 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((X2 ◇ X2) ◇ X1) := superpose eq704 eq704 -- superposition 704,704
    have eq1473 (X0 X1 X2 X3 X4 X5 : G) : (X5 ◇ X5) = ((((X3 ◇ X4) ◇ X3) ◇ ((X3 ◇ X4) ◇ X3)) ◇ (((X2 ◇ X1) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X2))) := superpose eq846 eq314 -- superposition 314,846
    have eq1477 (X0 X5 : G) : (X0 ◇ X0) = (X5 ◇ X5) := superpose eq647 eq1473 -- forward demodulation 1473,647
    have eq1725 (X0 : G) : (X0 ◇ X0) ≠ (sK0 ◇ sK0) := superpose eq1477 eq7 -- superposition 7,1477
    subsumption eq1725 eq1477
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X1) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X1)) ◇ X1)) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq18 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ ((X1 ◇ X2) ◇ X1)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X1)) ◇ X1) ◇ ((X1 ◇ X2) ◇ X1))) ◇ ((X1 ◇ X2) ◇ X1))) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq22 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (((X1 ◇ X2) ◇ X1) ◇ (((X0 ◇ X0) ◇ (X2 ◇ X1)) ◇ X1)) := superpose eq8 eq7 -- superposition 7,8
  have eq24 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X0)) ◇ X1)) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq25 (X0 X1 X2 X3 X4 X5 : G) : (((((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X3)) ◇ X3) ◇ ((X3 ◇ X2) ◇ X3)) ◇ ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X3)) ◇ X3)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ X0) ◇ ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X3)) ◇ X3))) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq28 (X0 X1 X2 : G) : (((X1 ◇ (X2 ◇ X2)) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq8 eq7 -- superposition 7,8
  have eq119 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ (X1 ◇ X1))) ◇ (X1 ◇ X1))) ◇ X0) = X3 := superpose eq7 eq24 -- superposition 24,7
  have eq120 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ (X1 ◇ X1))) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X0)) = X3 := superpose eq22 eq24 -- superposition 24,22
  have eq122 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X3) ◇ (X3 ◇ X3))) ◇ (X1 ◇ X1))) ◇ X0) := superpose eq24 eq24 -- superposition 24,24
  have eq125 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X0)) = X3 := superpose eq8 eq24 -- superposition 24,8
  have eq127 (X0 X1 X2 X3 : G) : (((X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3))) ◇ X1) ◇ (X0 ◇ X1)) = X1 := superpose eq24 eq7 -- superposition 7,24
  have eq129 (X0 X1 X2 X3 : G) : (X1 ◇ X1) = ((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X2 ◇ X2))) ◇ (X2 ◇ X2)) ◇ (X0 ◇ (X2 ◇ X2))) := superpose eq24 eq22 -- superposition 22,24
  have eq137 (X1 X3 : G) : (X3 ◇ (X1 ◇ X1)) = X3 := superpose eq125 eq120 -- forward demodulation 120,125
  have eq169 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ X0)) ◇ ((X2 ◇ X2) ◇ X0))) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((((X6 ◇ X6) ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ X0)) ◇ ((X2 ◇ X2) ◇ X0)))) ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ X0)) ◇ ((X2 ◇ X2) ◇ X0)))) = X5 := superpose eq28 eq18 -- superposition 18,28
  have eq187 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ (X0 ◇ ((X0 ◇ (X2 ◇ X2)) ◇ X0))) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((((X6 ◇ X6) ◇ X1) ◇ (((X3 ◇ X3) ◇ X0) ◇ ((X0 ◇ (X2 ◇ X2)) ◇ X0))) ◇ ((X0 ◇ (X2 ◇ X2)) ◇ X0)) ◇ (X0 ◇ ((X0 ◇ (X2 ◇ X2)) ◇ X0)))) ◇ (X0 ◇ ((X0 ◇ (X2 ◇ X2)) ◇ X0)))) = X5 := superpose eq28 eq18 -- superposition 18,28
  have eq207 (X0 X1 X3 X4 X5 X6 : G) : ((X1 ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((((X6 ◇ X6) ◇ X1) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0)))) ◇ (X0 ◇ (X0 ◇ X0)))) = X5 := superpose eq137 eq187 -- forward demodulation 187,137
  have eq215 (X0 X1 X2 X4 X5 X6 : G) : ((X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X0))) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((((X6 ◇ X6) ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X0)))) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X0)))) = X5 := superpose eq137 eq169 -- forward demodulation 169,137
  have eq224 (X0 X1 X3 X4 X5 X6 : G) : ((X1 ◇ X0) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((((X6 ◇ X6) ◇ X1) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ X0)) ◇ X0)) = X5 := superpose eq137 eq207 -- forward demodulation 207,137
  have eq227 (X0 X1 X2 X4 X5 X6 : G) : ((X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0))) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((((X6 ◇ X6) ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)))) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)))) = X5 := superpose eq137 eq215 -- forward demodulation 215,137
  have eq234 (X0 X1 X3 X4 X5 X6 : G) : ((X1 ◇ X0) ◇ ((((X4 ◇ X4) ◇ X5) ◇ ((((X6 ◇ X6) ◇ X1) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X0 ◇ X0))) ◇ X0)) ◇ X0)) = X5 := superpose eq137 eq224 -- forward demodulation 224,137
  have eq236 (X0 X1 X2 X4 X5 X6 : G) : ((X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0))) ◇ (((X4 ◇ X4) ◇ X5) ◇ (((((X6 ◇ X6) ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0))))) = X5 := superpose eq137 eq227 -- forward demodulation 227,137
  have eq241 (X0 X1 X3 X4 X5 X6 : G) : ((X1 ◇ X0) ◇ ((((X4 ◇ X4) ◇ X5) ◇ ((((X6 ◇ X6) ◇ X1) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X0)) ◇ X0)) = X5 := superpose eq137 eq234 -- forward demodulation 234,137
  have eq243 (X0 X1 X2 X4 X5 X6 : G) : ((X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0))) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((((X6 ◇ X6) ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)))) = X5 := superpose eq137 eq236 -- forward demodulation 236,137
  have eq246 (X0 X1 X2 X4 X5 X6 : G) : (X1 ◇ (((X4 ◇ X4) ◇ X5) ◇ ((((X6 ◇ X6) ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)))) = X5 := superpose eq137 eq243 -- forward demodulation 243,137
  have eq259 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ X1) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X2 ◇ X2) ◇ X3) ◇ X1) ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X0 ◇ X0) ◇ X1)))) = X3 := superpose eq28 eq25 -- superposition 25,28
  have eq272 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)) ◇ X4)) ◇ (X5 ◇ X6)) ◇ X6) ◇ ((X6 ◇ X5) ◇ X6)) ◇ ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)) ◇ X4)) ◇ (X5 ◇ X6)) ◇ X6)) ◇ (X0 ◇ ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3)) ◇ X4)) ◇ (X5 ◇ X6)) ◇ X6))) = X4 := superpose eq24 eq25 -- superposition 25,24
  have eq340 (X0 X1 X2 X4 X5 X6 : G) : (((((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ X4)) ◇ (X5 ◇ X6)) ◇ X6) ◇ ((X6 ◇ X5) ◇ X6)) ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ X4)) ◇ (X5 ◇ X6)) ◇ X6)) ◇ (X0 ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ X4)) ◇ (X5 ◇ X6)) ◇ X6))) = X4 := superpose eq137 eq272 -- forward demodulation 272,137
  have eq344 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((((X2 ◇ X2) ◇ X3) ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)))) = X3 := superpose eq137 eq259 -- forward demodulation 259,137
  have eq361 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) = X3 := superpose eq137 eq344 -- forward demodulation 344,137
  have eq374 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) = X3 := superpose eq137 eq361 -- forward demodulation 361,137
  have eq498 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) = X2 := superpose eq137 eq24 -- superposition 24,137
  have eq517 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq137 eq498 -- forward demodulation 498,137
  have eq3804 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (((((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X5)) ◇ X6) ◇ ((X7 ◇ X7) ◇ X6)))) ◇ (X8 ◇ X9)) ◇ X9) ◇ ((X9 ◇ X8) ◇ X9)) ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X5)) ◇ X6) ◇ ((X7 ◇ X7) ◇ X6)))) ◇ (X8 ◇ X9)) ◇ X9)) ◇ (X0 ◇ ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X5)) ◇ X6) ◇ ((X7 ◇ X7) ◇ X6)))) ◇ (X8 ◇ X9)) ◇ X9))) = X5 := superpose eq246 eq25 -- superposition 25,246
  have eq3807 (X3 X4 X5 X6 X7 : G) : ((((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X5)) ◇ X6) ◇ ((X7 ◇ X7) ◇ X6)) = X5 := superpose eq340 eq3804 -- forward demodulation 3804,340
  have eq3942 (X5 X6 X7 : G) : ((X5 ◇ X6) ◇ ((X7 ◇ X7) ◇ X6)) = X5 := superpose eq517 eq3807 -- forward demodulation 3807,517
  have eq6707 (X0 X1 X2 X3 X4 : G) : ((((X4 ◇ X4) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X3 ◇ X3)) = (((X1 ◇ X2) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq122 eq7 -- superposition 7,122
  have eq6791 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = ((((X4 ◇ X4) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X3 ◇ X3)) := superpose eq3942 eq6707 -- forward demodulation 6707,3942
  have eq6923 (X0 X1 X2 X4 : G) : (X1 ◇ X2) = (((X4 ◇ X4) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq137 eq6791 -- forward demodulation 6791,137
  have eq7032 (X1 X2 X4 : G) : (X1 ◇ X2) = ((X4 ◇ X4) ◇ (X2 ◇ X1)) := superpose eq137 eq6923 -- forward demodulation 6923,137
  have eq7314 (X0 X1 X2 X3 X5 X6 : G) : (((X3 ◇ X3) ◇ (((((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X0))) ◇ X5) ◇ (X6 ◇ (X3 ◇ X3))) ◇ (X3 ◇ X3))) ◇ X5) = X6 := superpose eq129 eq119 -- superposition 119,129
  have eq7588 (X0 X1 X2 X3 X5 X6 : G) : (((X3 ◇ X3) ◇ ((((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X0))) ◇ X5) ◇ (X6 ◇ (X3 ◇ X3)))) ◇ X5) = X6 := superpose eq7032 eq7314 -- forward demodulation 7314,7032
  have eq7799 (X0 X1 X2 X3 X5 X6 : G) : (((X6 ◇ (X3 ◇ X3)) ◇ (((((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X0))) ◇ X5)) ◇ X5) = X6 := superpose eq7032 eq7588 -- forward demodulation 7588,7032
  have eq7945 (X0 X3 X5 X6 : G) : (((X6 ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X5)) ◇ X5) = X6 := superpose eq127 eq7799 -- forward demodulation 7799,127
  have eq8037 (X0 X5 X6 : G) : ((X6 ◇ ((X0 ◇ X0) ◇ X5)) ◇ X5) = X6 := superpose eq137 eq7945 -- forward demodulation 7945,137
  have eq9456 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ ((((X4 ◇ X4) ◇ X5) ◇ ((((X6 ◇ X6) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X7 ◇ X7) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) = X5 := superpose eq374 eq241 -- superposition 241,374
  have eq9866 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ ((((X4 ◇ X4) ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X1 ◇ X1) ◇ X2))) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) = X5 := superpose eq8037 eq9456 -- forward demodulation 9456,8037
  have eq10053 (X0 X2 X3 X4 X5 : G) : (X0 ◇ ((((X4 ◇ X4) ◇ X5) ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) = X5 := superpose eq517 eq9866 -- forward demodulation 9866,517
  subsumption eq15 eq10053

set_option maxHeartbeats 1500000 in
theorem Equation90271271_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation90271271 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X3) ◇ ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3)) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X4) ◇ ((((((X1 ◇ X2) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3)) ◇ X5) ◇ (((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3))) ◇ X4)) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq10 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) ◇ (X1 ◇ X2)) = ((((X1 ◇ X2) ◇ X3) ◇ X4) ◇ ((X0 ◇ (X3 ◇ (X1 ◇ X2))) ◇ X4)) := superpose eq6 eq6 -- superposition 6,6
    have eq11 (X0 X1 X2 X3 X4 X5 : G) : (((((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3)) ◇ X4) ◇ ((((((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3) ◇ ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3)) ◇ X5) ◇ X0) ◇ X4)) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq12 (X0 X1 X2 : G) : (((X1 ◇ (((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ X1))) ◇ X2) ◇ (X0 ◇ X2)) = X1 := superpose eq6 eq6 -- superposition 6,6
    have eq13 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X3 ◇ (X1 ◇ X1))) ◇ (X2 ◇ X1))) ◇ X0) = X3 := superpose eq6 eq6 -- superposition 6,6
    have eq39 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X4) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X3) ◇ (X0 ◇ (X1 ◇ X1))) ◇ (X2 ◇ X1)) ◇ (X1 ◇ X2))) ◇ X3)) = X4 := superpose eq13 eq6 -- superposition 6,13
    have eq283 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X3 ◇ (((X0 ◇ X1) ◇ X2) ◇ ((((X0 ◇ X0) ◇ X3) ◇ (X1 ◇ X0)) ◇ X2))) ◇ ((((((X0 ◇ X1) ◇ X2) ◇ ((((X0 ◇ X0) ◇ X3) ◇ (X1 ◇ X0)) ◇ X2)) ◇ X4) ◇ X5) ◇ ((X6 ◇ (X4 ◇ (((X0 ◇ X1) ◇ X2) ◇ ((((X0 ◇ X0) ◇ X3) ◇ (X1 ◇ X0)) ◇ X2)))) ◇ X5))) = X6 := superpose eq10 eq8 -- superposition 8,10
    have eq325 (X3 X4 X5 X6 : G) : ((X3 ◇ X3) ◇ (((X3 ◇ X4) ◇ X5) ◇ ((X6 ◇ (X4 ◇ X3)) ◇ X5))) = X6 := superpose eq6 eq283 -- forward demodulation 283,6
    have eq356 (X0 X1 X2 X3 : G) : ((X0 ◇ (((X0 ◇ X0) ◇ X2) ◇ (X0 ◇ X0))) ◇ X1) = ((X1 ◇ X1) ◇ (((X1 ◇ X2) ◇ X3) ◇ (X0 ◇ X3))) := superpose eq12 eq325 -- superposition 325,12
    have eq1518 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ X2) ◇ (X3 ◇ X2))) ◇ (X1 ◇ X0)) = X3 := superpose eq356 eq12 -- superposition 12,356
    have eq1759 (X0 X1 X2 X3 : G) : (((X1 ◇ X0) ◇ X3) ◇ ((((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2)) ◇ X3)) = X1 := superpose eq1518 eq12 -- superposition 12,1518
    have eq1763 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = (((((X3 ◇ X4) ◇ X5) ◇ ((((X3 ◇ X3) ◇ X1) ◇ (X4 ◇ X3)) ◇ X5)) ◇ X6) ◇ (X0 ◇ X6)) := superpose eq1518 eq8 -- superposition 8,1518
    have eq1791 (X0 X1 X2 X6 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((X1 ◇ X6) ◇ (X0 ◇ X6)) := superpose eq6 eq1763 -- forward demodulation 1763,6
    have eq2330 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ X2) ◇ X3)) ◇ (X1 ◇ X0)) ◇ X2) = X3 := superpose eq1759 eq11 -- superposition 11,1759
    have eq2460 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ (X0 ◇ (X1 ◇ X1))) ◇ (X1 ◇ X1)) := superpose eq6 eq2330 -- superposition 2330,6
    have eq2522 (X0 X1 : G) : (X0 ◇ X0) = (((X1 ◇ (X1 ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq2460 eq2460 -- superposition 2460,2460
    have eq2559 (X0 X1 X2 : G) : (X0 ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X0))) := superpose eq2460 eq2330 -- superposition 2330,2460
    have eq2585 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq2460 eq2522 -- forward demodulation 2522,2460
    have eq2604 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq2585 eq1791 -- superposition 1791,2585
    have eq2829 (X0 X1 X2 : G) : (X0 ◇ X0) = (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X1)) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X1))) ◇ (X1 ◇ X1)) := superpose eq39 eq13 -- superposition 13,39
    have eq2830 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq2559 eq2829 -- forward demodulation 2829,2559
    have eq2831 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq2604 eq2830 -- forward demodulation 2830,2604
    have eq2963 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq2831 eq7 -- superposition 7,2831
    subsumption eq2963 eq2831
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X3) ◇ ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3)) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq20 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X4) ◇ ((((((X1 ◇ X2) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3)) ◇ X5) ◇ (((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3))) ◇ X4)) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq21 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X4) ◇ (X3 ◇ (X1 ◇ X2))) ◇ ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3))) = X4 := superpose eq7 eq7 -- superposition 7,7
  have eq25 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ X3) ◇ ((((X0 ◇ X0) ◇ X4) ◇ (X2 ◇ X1)) ◇ X3)) = X4 := superpose eq8 eq7 -- superposition 7,8
  have eq28 (X0 X1 X2 X3 : G) : (X1 ◇ X1) = (((X1 ◇ X2) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X2 ◇ X1)) ◇ X3)) := superpose eq8 eq7 -- superposition 7,8
  have eq34 (X0 X1 X2 : G) : (((X1 ◇ (X1 ◇ X1)) ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = X1 := superpose eq8 eq7 -- superposition 7,8
  have eq35 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X3 ◇ (X1 ◇ X1))) ◇ (X2 ◇ X1))) ◇ X0) = X3 := superpose eq7 eq7 -- superposition 7,7
  have eq37 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ (((X1 ◇ X1) ◇ X3) ◇ (X2 ◇ X1))) ◇ (X0 ◇ X0)) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq39 (X0 X1 X2 X3 : G) : (((X1 ◇ (X0 ◇ X0)) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) = X1 := superpose eq8 eq34 -- superposition 34,8
  have eq98 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X3 ◇ X3) ◇ (X1 ◇ (X2 ◇ X2)))) = X1 := superpose eq8 eq39 -- superposition 39,8
  have eq174 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ X1))) ◇ (X0 ◇ X0)) = X4 := superpose eq8 eq25 -- superposition 25,8
  have eq275 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ X0))) ◇ (X2 ◇ X1))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X4 := superpose eq28 eq25 -- superposition 25,28
  have eq284 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X1) = ((X0 ◇ X0) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ X3) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X2)))) := superpose eq28 eq39 -- superposition 39,28
  have eq292 (X0 X1 X3 : G) : (X0 ◇ X1) = ((X3 ◇ X3) ◇ (X1 ◇ X0)) := superpose eq98 eq284 -- forward demodulation 284,98
  have eq296 (X0 X4 : G) : (X4 ◇ (X0 ◇ X0)) = X4 := superpose eq174 eq275 -- forward demodulation 275,174
  have eq718 (X0 X1 X2 X3 : G) : (((X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1))) ◇ X0) ◇ (X3 ◇ X3)) = X1 := superpose eq25 eq37 -- superposition 37,25
  have eq785 (X0 X1 X2 : G) : ((X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1))) ◇ X0) = X1 := superpose eq296 eq718 -- forward demodulation 718,296
  have eq832 (X0 X1 X2 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X1 := superpose eq296 eq785 -- forward demodulation 785,296
  have eq1704 (X0 X1 X2 X3 : G) : (X1 ◇ (((((X0 ◇ (X2 ◇ X2)) ◇ (X0 ◇ (X2 ◇ X2))) ◇ X3) ◇ (X0 ◇ (X0 ◇ (X2 ◇ X2)))) ◇ ((X0 ◇ X0) ◇ X1))) = X3 := superpose eq832 eq21 -- superposition 21,832
  have eq1790 (X0 X1 X3 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X3) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1))) = X3 := superpose eq296 eq1704 -- forward demodulation 1704,296
  have eq1911 (X0 X1 X3 : G) : (X1 ◇ (((X0 ◇ X0) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1))) = X3 := superpose eq296 eq1790 -- forward demodulation 1790,296
  have eq3897 (X0 X1 X2 X3 X4 X5 : G) : (((((((X3 ◇ X4) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5)) ◇ (((X3 ◇ X4) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5))) ◇ (((((X3 ◇ X3) ◇ X1) ◇ (X4 ◇ X3)) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5))) ◇ (X0 ◇ (((X3 ◇ X4) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5)))) ◇ (((X3 ◇ X4) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5))) = ((X1 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq35 eq20 -- superposition 20,35
  have eq4056 (X0 X1 X2 X3 X4 X5 : G) : ((((((X3 ◇ X4) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5)) ◇ (((X3 ◇ X4) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5))) ◇ (((((X3 ◇ X3) ◇ X1) ◇ (X4 ◇ X3)) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5))) ◇ (X0 ◇ (((X3 ◇ X4) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5)))) = ((X1 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq296 eq3897 -- forward demodulation 3897,296
  have eq4278 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((((((X3 ◇ X4) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5)) ◇ (((X3 ◇ X4) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5))) ◇ (((((X3 ◇ X3) ◇ X1) ◇ (X4 ◇ X3)) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5))) ◇ X0) := superpose eq296 eq4056 -- forward demodulation 4056,296
  have eq4458 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X2) ◇ (X0 ◇ X2)) = ((((X3 ◇ X4) ◇ X5) ◇ ((((X3 ◇ X3) ◇ X1) ◇ (X4 ◇ X3)) ◇ X5)) ◇ X0) := superpose eq292 eq4278 -- forward demodulation 4278,292
  have eq4600 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq7 eq4458 -- forward demodulation 4458,7
  have eq4925 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq4600 eq15 -- superposition 15,4600
  subsumption eq4925 eq1911

set_option maxHeartbeats 1500000 in
theorem Equation90276806_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation90276806 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  let sKf3 : G := (sK1 ◇ sK1)
  let sKf4 : G := (sKf3 ◇ sK0)
  let sKf5 : G := (sKf4 ◇ sK2)
  let sKf6 : G := (sKf3 ◇ sK1)
  let sKf7 : G := (sKf6 ◇ sK2)
  let sKf8 : G := (sKf5 ◇ sKf7)
  let sKf9 : G := (sK1 ◇ sKf8)
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X3) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 8
  have eq9 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq8 ..) -- reorient equations 8
  have eq10 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 10
  have eq11 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 12
  have eq13 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 14
  have eq15 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 16
  have eq17 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 18
  have eq19 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 20
  have eq21 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sK0 ≠ sKf9 := mod_symm eq7 -- definition folding 7,21,19,17,15,9,13,11,9
  have eq26 (X0 X1 : G) : ((sKf4 ◇ X0) ◇ ((((sK0 ◇ sK0) ◇ X1) ◇ (sK0 ◇ sKf3)) ◇ X0)) = X1 := superpose eq11 eq6 -- superposition 6,11
  have eq27 (X0 X1 : G) : ((sKf6 ◇ X0) ◇ ((((sK1 ◇ sK1) ◇ X1) ◇ (sK1 ◇ sKf3)) ◇ X0)) = X1 := superpose eq15 eq6 -- superposition 6,15
  have eq32 (X0 X1 X2 : G) : (((X0 ◇ sK1) ◇ X1) ◇ (((sKf3 ◇ X2) ◇ (sK1 ◇ X0)) ◇ X1)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq35 (X0 X1 : G) : ((sKf3 ◇ X0) ◇ (((sKf3 ◇ X1) ◇ sKf3) ◇ X0)) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq37 (X0 X1 : G) : (((sK0 ◇ sKf3) ◇ X0) ◇ ((((sKf3 ◇ sKf3) ◇ X1) ◇ sKf4) ◇ X0)) = X1 := superpose eq11 eq6 -- superposition 6,11
  have eq44 (X0 X1 : G) : ((sKf6 ◇ X0) ◇ (((sKf3 ◇ X1) ◇ (sK1 ◇ sKf3)) ◇ X0)) = X1 := superpose eq9 eq27 -- forward demodulation 27,9
  have eq45 (X0 : G) : (sKf4 ◇ (((sKf3 ◇ X0) ◇ sKf3) ◇ sK0)) = X0 := superpose eq11 eq35 -- superposition 35,11
  have eq46 (X0 : G) : (sKf6 ◇ (((sKf3 ◇ X0) ◇ sKf3) ◇ sK1)) = X0 := superpose eq15 eq35 -- superposition 35,15
  have eq47 (X0 : G) : sK0 = ((sKf3 ◇ X0) ◇ ((sKf4 ◇ sKf3) ◇ X0)) := superpose eq11 eq35 -- superposition 35,11
  have eq48 (X0 : G) : sK1 = ((sKf3 ◇ X0) ◇ ((sKf6 ◇ sKf3) ◇ X0)) := superpose eq15 eq35 -- superposition 35,15
  have eq62 : sK0 = (sKf6 ◇ ((sKf4 ◇ sKf3) ◇ sK1)) := superpose eq11 eq46 -- superposition 46,11
  have eq111 (X0 : G) : sK0 = ((sKf6 ◇ X0) ◇ ((sKf4 ◇ (sK1 ◇ sKf3)) ◇ X0)) := superpose eq11 eq44 -- superposition 44,11
  have eq114 (X0 : G) : sK1 = ((sKf3 ◇ (((sKf3 ◇ X0) ◇ (sK1 ◇ sKf3)) ◇ sKf3)) ◇ X0) := superpose eq44 eq48 -- superposition 48,44
  have eq117 (X0 X1 X2 : G) : (((sKf3 ◇ X0) ◇ (sK1 ◇ sKf3)) ◇ sKf6) = (((X1 ◇ sKf6) ◇ X2) ◇ ((X0 ◇ (sKf6 ◇ X1)) ◇ X2)) := superpose eq44 eq6 -- superposition 6,44
  have eq163 : (((sKf3 ◇ sKf3) ◇ (sK1 ◇ sKf3)) ◇ sKf3) = (sKf6 ◇ (sK1 ◇ sK1)) := superpose eq114 eq46 -- superposition 46,114
  have eq172 : (sKf6 ◇ sKf3) = (((sKf3 ◇ sKf3) ◇ (sK1 ◇ sKf3)) ◇ sKf3) := superpose eq9 eq163 -- forward demodulation 163,9
  have eq174 : sK1 = ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sKf3) := superpose eq172 eq114 -- superposition 114,172
  have eq175 : sKf3 = ((sKf6 ◇ sKf3) ◇ (sKf6 ◇ sKf3)) := superpose eq172 eq44 -- superposition 44,172
  have eq181 (X0 : G) : (sKf6 ◇ sKf3) = ((sKf3 ◇ X0) ◇ (sK1 ◇ X0)) := superpose eq174 eq35 -- superposition 35,174
  have eq182 (X0 : G) : (sK1 ◇ (((((sKf6 ◇ sKf3) ◇ (sKf6 ◇ sKf3)) ◇ X0) ◇ ((sKf6 ◇ sKf3) ◇ sKf3)) ◇ sKf3)) = X0 := superpose eq174 eq6 -- superposition 6,174
  have eq185 (X0 : G) : (sK1 ◇ (((sKf3 ◇ X0) ◇ ((sKf6 ◇ sKf3) ◇ sKf3)) ◇ sKf3)) = X0 := superpose eq175 eq182 -- forward demodulation 182,175
  have eq205 (X0 : G) : sKf3 = ((sKf6 ◇ X0) ◇ ((sKf6 ◇ sKf3) ◇ X0)) := superpose eq181 eq44 -- superposition 44,181
  have eq206 : (sKf6 ◇ sKf3) = ((sKf6 ◇ sKf3) ◇ sKf3) := superpose eq181 eq172 -- superposition 172,181
  have eq219 : sK1 = ((sKf3 ◇ sKf3) ◇ (sKf6 ◇ sKf3)) := superpose eq206 eq48 -- superposition 48,206
  have eq232 (X0 : G) : sKf3 = (X0 ◇ ((sKf6 ◇ sKf3) ◇ (((sKf3 ◇ X0) ◇ sKf3) ◇ sK1))) := superpose eq46 eq205 -- superposition 205,46
  have eq233 : sKf3 = (sK0 ◇ ((sKf6 ◇ sKf3) ◇ ((sKf4 ◇ sKf3) ◇ sK1))) := superpose eq62 eq205 -- superposition 205,62
  have eq239 : sKf3 = ((sKf6 ◇ (sKf6 ◇ sKf3)) ◇ sKf3) := superpose eq175 eq205 -- superposition 205,175
  have eq341 : sK1 = (sK1 ◇ ((sKf6 ◇ ((sKf6 ◇ sKf3) ◇ sKf3)) ◇ sKf3)) := superpose eq15 eq185 -- superposition 185,15
  have eq342 (X0 : G) : (sK1 ◇ (((sKf3 ◇ X0) ◇ (sKf6 ◇ sKf3)) ◇ sKf3)) = X0 := superpose eq206 eq185 -- superposition 185,206
  have eq352 : sK1 = (sK1 ◇ ((sKf6 ◇ (sKf6 ◇ sKf3)) ◇ sKf3)) := superpose eq206 eq341 -- forward demodulation 341,206
  have eq356 : sK1 = (sK1 ◇ sKf3) := superpose eq239 eq352 -- forward demodulation 352,239
  have eq359 (X0 : G) : sK0 = ((sKf6 ◇ X0) ◇ ((sKf4 ◇ sK1) ◇ X0)) := superpose eq356 eq111 -- superposition 111,356
  have eq380 : (sKf6 ◇ sKf3) = ((sKf3 ◇ sKf3) ◇ sK1) := superpose eq356 eq181 -- superposition 181,356
  have eq886 : ((sKf6 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ sK1)) = (sK1 ◇ ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sKf3)) := superpose eq232 eq342 -- superposition 342,232
  have eq911 : (sK1 ◇ sK1) = ((sKf6 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ sK1)) := superpose eq174 eq886 -- forward demodulation 886,174
  have eq938 : sKf3 = ((sKf6 ◇ sKf3) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ sK1)) := superpose eq9 eq911 -- forward demodulation 911,9
  have eq966 : sKf3 = (sKf3 ◇ sKf3) := superpose eq938 eq232 -- superposition 232,938
  have eq984 : (sKf3 ◇ sK1) = (sKf6 ◇ sKf3) := superpose eq966 eq380 -- superposition 380,966
  have eq987 (X0 : G) : (sKf3 ◇ (((sKf3 ◇ X0) ◇ sKf3) ◇ sKf3)) = X0 := superpose eq966 eq35 -- superposition 35,966
  have eq991 : sKf3 = (sKf4 ◇ ((sKf3 ◇ sKf3) ◇ sK0)) := superpose eq966 eq45 -- superposition 45,966
  have eq993 : sK0 = (sKf3 ◇ ((sKf4 ◇ sKf3) ◇ sKf3)) := superpose eq966 eq47 -- superposition 47,966
  have eq1023 : sKf3 = (sKf4 ◇ (sKf3 ◇ sK0)) := superpose eq966 eq991 -- forward demodulation 991,966
  have eq1028 : sKf6 = (sKf6 ◇ sKf3) := superpose eq15 eq984 -- forward demodulation 984,15
  have eq1037 : sKf3 = (sKf4 ◇ sKf4) := superpose eq11 eq1023 -- forward demodulation 1023,11
  have eq1054 : sKf3 = (sKf6 ◇ sKf6) := superpose eq1028 eq175 -- superposition 175,1028
  have eq1060 : sK1 = ((sKf3 ◇ sKf3) ◇ sKf6) := superpose eq1028 eq219 -- superposition 219,1028
  have eq1061 (X0 : G) : sKf3 = (X0 ◇ (sKf6 ◇ (((sKf3 ◇ X0) ◇ sKf3) ◇ sK1))) := superpose eq1028 eq232 -- superposition 232,1028
  have eq1062 : sKf3 = (sK0 ◇ (sKf6 ◇ ((sKf4 ◇ sKf3) ◇ sK1))) := superpose eq1028 eq233 -- superposition 233,1028
  have eq1097 : sKf3 = (sK0 ◇ sK0) := superpose eq62 eq1062 -- forward demodulation 1062,62
  have eq1098 (X0 : G) : sKf3 = (X0 ◇ X0) := superpose eq46 eq1061 -- forward demodulation 1061,46
  have eq1099 : sK1 = (sKf3 ◇ sKf6) := superpose eq966 eq1060 -- forward demodulation 1060,966
  have eq1123 : sK0 = (sKf3 ◇ ((sKf4 ◇ sK1) ◇ sKf6)) := superpose eq1054 eq359 -- superposition 359,1054
  have eq1128 (X0 X1 X2 : G) : (((X0 ◇ sKf6) ◇ X1) ◇ (((sKf3 ◇ X2) ◇ (sKf6 ◇ X0)) ◇ X1)) = X2 := superpose eq1054 eq6 -- superposition 6,1054
  have eq1129 (X2 : G) : (((sKf3 ◇ (sKf3 ◇ X2)) ◇ (sK1 ◇ sKf3)) ◇ sKf6) = X2 := superpose eq117 eq1128 -- forward demodulation 1128,117
  have eq1135 (X2 : G) : (((sKf3 ◇ (sKf3 ◇ X2)) ◇ sK1) ◇ sKf6) = X2 := superpose eq356 eq1129 -- forward demodulation 1129,356
  have eq1149 (X0 : G) : ((sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) ◇ sKf3) = X0 := superpose eq1098 eq35 -- superposition 35,1098
  have eq1161 : sK0 = ((sKf3 ◇ (sKf4 ◇ sKf3)) ◇ sKf3) := superpose eq1098 eq47 -- superposition 47,1098
  have eq1281 (X0 : G) : sKf6 = ((sKf3 ◇ X0) ◇ ((sK1 ◇ sKf3) ◇ X0)) := superpose eq1099 eq35 -- superposition 35,1099
  have eq1286 : sK0 = (sK1 ◇ ((sKf4 ◇ sKf3) ◇ sKf6)) := superpose eq1099 eq47 -- superposition 47,1099
  have eq1318 (X0 : G) : sKf6 = ((sKf3 ◇ X0) ◇ (sK1 ◇ X0)) := superpose eq356 eq1281 -- forward demodulation 1281,356
  have eq2014 (X0 : G) : (sKf4 ◇ sKf3) = ((sKf3 ◇ X0) ◇ (sK0 ◇ X0)) := superpose eq1161 eq35 -- superposition 35,1161
  have eq2326 : ((sKf4 ◇ sKf3) ◇ sKf3) = (sKf3 ◇ ((sK0 ◇ sKf3) ◇ sKf3)) := superpose eq993 eq987 -- superposition 987,993
  have eq2328 : ((sKf4 ◇ sK1) ◇ sKf6) = (sKf3 ◇ ((sK0 ◇ sKf3) ◇ sKf3)) := superpose eq1123 eq987 -- superposition 987,1123
  have eq2394 : ((sKf4 ◇ sKf3) ◇ sKf3) = ((sKf4 ◇ sK1) ◇ sKf6) := superpose eq2328 eq2326 -- forward demodulation 2326,2328
  have eq3094 (X0 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (sKf3 ◇ (X0 ◇ sKf3)) := superpose eq1149 eq987 -- superposition 987,1149
  have eq3096 (X0 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (sKf6 ◇ (X0 ◇ sK1)) := superpose eq1149 eq46 -- superposition 46,1149
  have eq3097 (X0 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (sKf4 ◇ (X0 ◇ sK0)) := superpose eq1149 eq45 -- superposition 45,1149
  have eq3105 (X0 : G) : (sKf6 ◇ (X0 ◇ sK1)) = (sKf4 ◇ (X0 ◇ sK0)) := superpose eq3097 eq3096 -- forward demodulation 3096,3097
  have eq3750 (X0 X1 : G) : (((X0 ◇ sK1) ◇ X1) ◇ (sKf6 ◇ X1)) = X0 := superpose eq1318 eq32 -- superposition 32,1318
  have eq4348 (X0 : G) : (sKf3 ◇ (X0 ◇ sKf3)) = (sKf4 ◇ (X0 ◇ sK0)) := superpose eq3097 eq3094 -- superposition 3094,3097
  have eq5014 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = (X0 ◇ (sKf6 ◇ sKf6)) := superpose eq1135 eq3750 -- superposition 3750,1135
  have eq5018 (X0 : G) : (sKf3 ◇ (sKf6 ◇ (X0 ◇ sK1))) = X0 := superpose eq1098 eq3750 -- superposition 3750,1098
  have eq5030 (X0 : G) : (((X0 ◇ sK1) ◇ sK2) ◇ sKf7) = X0 := superpose eq17 eq3750 -- superposition 3750,17
  have eq5034 (X0 : G) : (((X0 ◇ sK1) ◇ sKf6) ◇ sKf3) = X0 := superpose eq1098 eq3750 -- superposition 3750,1098
  have eq5068 (X0 : G) : (sKf3 ◇ (sKf4 ◇ (X0 ◇ sK0))) = X0 := superpose eq3105 eq5018 -- forward demodulation 5018,3105
  have eq5072 (X0 : G) : (X0 ◇ sKf3) = (sKf3 ◇ (sKf3 ◇ X0)) := superpose eq1054 eq5014 -- forward demodulation 5014,1054
  have eq5133 (X0 : G) : (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf3))) = X0 := superpose eq4348 eq5068 -- forward demodulation 5068,4348
  have eq5178 (X0 : G) : ((X0 ◇ sKf3) ◇ sKf3) = X0 := superpose eq5072 eq5133 -- forward demodulation 5133,5072
  have eq5260 : (sKf4 ◇ sKf3) = (((sKf4 ◇ sK1) ◇ sKf6) ◇ sKf3) := superpose eq2394 eq5178 -- superposition 5178,2394
  have eq5301 : sK0 = (sKf3 ◇ sKf4) := superpose eq5178 eq993 -- superposition 993,5178
  have eq5336 : sKf4 = (sKf4 ◇ sKf3) := superpose eq5034 eq5260 -- forward demodulation 5260,5034
  have eq5405 : sK0 = (sK0 ◇ ((sKf4 ◇ sKf3) ◇ sKf4)) := superpose eq5301 eq47 -- superposition 47,5301
  have eq5462 : sK0 = (sK0 ◇ (sKf4 ◇ sKf4)) := superpose eq5336 eq5405 -- forward demodulation 5405,5336
  have eq5483 : sK0 = (sK0 ◇ sKf3) := superpose eq1037 eq5462 -- forward demodulation 5462,1037
  have eq5501 (X0 : G) : (sK0 ◇ sKf3) = (((sK0 ◇ sKf3) ◇ X0) ◇ (((sKf4 ◇ sKf3) ◇ sKf4) ◇ X0)) := superpose eq2014 eq37 -- superposition 37,2014
  have eq5548 (X0 : G) : (sK0 ◇ sKf3) = (((sK0 ◇ sKf3) ◇ X0) ◇ ((sKf4 ◇ sKf4) ◇ X0)) := superpose eq5336 eq5501 -- forward demodulation 5501,5336
  have eq5580 (X0 : G) : (sK0 ◇ sKf3) = (((sK0 ◇ sKf3) ◇ X0) ◇ (sKf3 ◇ X0)) := superpose eq1037 eq5548 -- forward demodulation 5548,1037
  have eq5601 (X0 : G) : sK0 = ((sK0 ◇ X0) ◇ (sKf3 ◇ X0)) := superpose eq5483 eq5580 -- forward demodulation 5580,5483
  have eq5644 : sK0 = (sK1 ◇ (sKf4 ◇ sKf6)) := superpose eq5336 eq1286 -- superposition 1286,5336
  have eq7234 (X0 : G) : (sKf3 ◇ sK0) = ((sKf4 ◇ X0) ◇ ((sK0 ◇ (sK0 ◇ sKf3)) ◇ X0)) := superpose eq5601 eq26 -- superposition 26,5601
  have eq7249 (X0 : G) : (sKf3 ◇ sK0) = ((sKf4 ◇ X0) ◇ ((sK0 ◇ sK0) ◇ X0)) := superpose eq5483 eq7234 -- forward demodulation 7234,5483
  have eq7280 (X0 : G) : (sKf3 ◇ sK0) = ((sKf4 ◇ X0) ◇ (sKf3 ◇ X0)) := superpose eq1097 eq7249 -- forward demodulation 7249,1097
  have eq7302 (X0 : G) : sKf4 = ((sKf4 ◇ X0) ◇ (sKf3 ◇ X0)) := superpose eq11 eq7280 -- forward demodulation 7280,11
  have eq7488 : sKf4 = ((sKf4 ◇ sKf6) ◇ sK1) := superpose eq1099 eq7302 -- superposition 7302,1099
  have eq7604 : (sKf4 ◇ sKf6) = ((sKf4 ◇ sK2) ◇ sKf7) := superpose eq7488 eq5030 -- superposition 5030,7488
  have eq7611 : (sKf5 ◇ sKf7) = (sKf4 ◇ sKf6) := superpose eq13 eq7604 -- forward demodulation 7604,13
  have eq7615 : sKf8 = (sKf4 ◇ sKf6) := superpose eq19 eq7611 -- forward demodulation 7611,19
  have eq7620 : sK0 = (sK1 ◇ sKf8) := superpose eq7615 eq5644 -- superposition 5644,7615
  have eq7708 : sK0 = sKf9 := superpose eq7620 eq21 -- superposition 21,7620
  subsumption eq7708 eq22

set_option maxHeartbeats 1500000 in
theorem Equation102401815_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation102401815 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  let sKf3 : G := (sK1 ◇ sK1)
  let sKf4 : G := (sKf3 ◇ sK0)
  let sKf5 : G := (sKf4 ◇ sK2)
  let sKf6 : G := (sKf3 ◇ sK1)
  let sKf7 : G := (sKf6 ◇ sK2)
  let sKf8 : G := (sKf5 ◇ sKf7)
  let sKf9 : G := (sK1 ◇ sKf8)
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X1))) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 8
  have eq9 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq8 ..) -- reorient equations 8
  have eq10 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 10
  have eq11 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 12
  have eq13 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 14
  have eq15 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 16
  have eq17 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 18
  have eq19 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 20
  have eq21 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sK0 ≠ sKf9 := mod_symm eq7 -- definition folding 7,21,19,17,15,9,13,11,9
  have eq23 (X0 X1 X2 : G) : ((sKf3 ◇ (X0 ◇ (X1 ◇ sK1))) ◇ (((X2 ◇ X2) ◇ sK1) ◇ X0)) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq25 (X0 X1 : G) : sK1 = ((sKf3 ◇ (X0 ◇ sKf3)) ◇ (((X1 ◇ X1) ◇ sK1) ◇ X0)) := superpose eq9 eq6 -- superposition 6,9
  have eq28 (X0 X1 : G) : sKf3 = (((sK1 ◇ sK1) ◇ (X0 ◇ sKf6)) ◇ (((X1 ◇ X1) ◇ sK1) ◇ X0)) := superpose eq15 eq6 -- superposition 6,15
  have eq29 (X0 X1 : G) : sKf4 = (((sK2 ◇ sK2) ◇ (X0 ◇ sKf5)) ◇ (((X1 ◇ X1) ◇ sK2) ◇ X0)) := superpose eq13 eq6 -- superposition 6,13
  have eq35 (X0 X1 : G) : sKf3 = ((sKf3 ◇ (X0 ◇ sKf6)) ◇ (((X1 ◇ X1) ◇ sK1) ◇ X0)) := superpose eq9 eq28 -- forward demodulation 28,9
  have eq36 (X0 : G) : sK1 = ((sKf3 ◇ (X0 ◇ sKf3)) ◇ ((sKf3 ◇ sK1) ◇ X0)) := superpose eq9 eq25 -- superposition 25,9
  have eq40 (X0 : G) : sK1 = ((sKf3 ◇ (X0 ◇ sKf3)) ◇ (sKf6 ◇ X0)) := superpose eq15 eq36 -- forward demodulation 36,15
  have eq41 : sK1 = ((sKf3 ◇ (sK2 ◇ sKf3)) ◇ sKf7) := superpose eq17 eq40 -- superposition 40,17
  have eq45 (X0 : G) : sKf3 = ((sKf3 ◇ (X0 ◇ sKf6)) ◇ ((sKf3 ◇ sK1) ◇ X0)) := superpose eq9 eq35 -- superposition 35,9
  have eq49 (X0 : G) : sKf3 = ((sKf3 ◇ (X0 ◇ sKf6)) ◇ (sKf6 ◇ X0)) := superpose eq15 eq45 -- forward demodulation 45,15
  have eq59 (X0 X1 : G) : ((X0 ◇ X0) ◇ sK1) = ((sKf3 ◇ sKf3) ◇ (((X1 ◇ X1) ◇ sK1) ◇ (sKf3 ◇ (sK1 ◇ sKf6)))) := superpose eq35 eq23 -- superposition 23,35
  have eq62 (X0 : G) : sKf6 = ((sKf3 ◇ sKf3) ◇ (((X0 ◇ X0) ◇ sK1) ◇ (sKf3 ◇ (sK1 ◇ sKf6)))) := superpose eq49 eq23 -- superposition 23,49
  have eq69 (X0 : G) : sKf6 = ((X0 ◇ X0) ◇ sK1) := superpose eq62 eq59 -- forward demodulation 59,62
  have eq78 (X0 X1 X2 : G) : (X1 ◇ X1) = ((sKf3 ◇ (X0 ◇ sKf6)) ◇ (((X2 ◇ X2) ◇ sK1) ◇ X0)) := superpose eq69 eq23 -- superposition 23,69
  have eq81 (X1 : G) : (X1 ◇ X1) = sKf3 := superpose eq35 eq78 -- forward demodulation 78,35
  have eq92 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ sKf3) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X0))) = X1 := superpose eq81 eq6 -- superposition 6,81
  have eq93 (X0 X1 : G) : ((sKf3 ◇ sKf3) ◇ (((X1 ◇ X1) ◇ sK1) ◇ (X0 ◇ sK1))) = X0 := superpose eq81 eq23 -- superposition 23,81
  have eq116 (X0 : G) : ((sKf3 ◇ sKf3) ◇ (sKf6 ◇ (X0 ◇ sK1))) = X0 := superpose eq69 eq93 -- forward demodulation 93,69
  have eq117 (X0 X1 : G) : (((X0 ◇ X0) ◇ sKf3) ◇ ((sKf3 ◇ X0) ◇ (X1 ◇ X0))) = X1 := superpose eq81 eq92 -- forward demodulation 92,81
  have eq127 (X0 : G) : (sKf3 ◇ (sKf6 ◇ (X0 ◇ sK1))) = X0 := superpose eq81 eq116 -- forward demodulation 116,81
  have eq128 (X0 X1 : G) : ((sKf3 ◇ sKf3) ◇ ((sKf3 ◇ X0) ◇ (X1 ◇ X0))) = X1 := superpose eq81 eq117 -- forward demodulation 117,81
  have eq131 (X0 X1 : G) : (sKf3 ◇ ((sKf3 ◇ X0) ◇ (X1 ◇ X0))) = X1 := superpose eq81 eq128 -- forward demodulation 128,81
  have eq211 (X0 X1 : G) : (X0 ◇ (((X1 ◇ X1) ◇ sK1) ◇ sKf6)) = X0 := superpose eq127 eq23 -- superposition 23,127
  have eq213 (X0 X1 X2 : G) : sKf3 = ((((sKf6 ◇ (X0 ◇ sK1)) ◇ (sKf6 ◇ (X0 ◇ sK1))) ◇ (X1 ◇ X0)) ◇ (((X2 ◇ X2) ◇ (sKf6 ◇ (X0 ◇ sK1))) ◇ X1)) := superpose eq127 eq6 -- superposition 6,127
  have eq214 (X0 X1 : G) : sKf3 = ((((sKf6 ◇ (X0 ◇ sK1)) ◇ (sKf6 ◇ (X0 ◇ sK1))) ◇ (X1 ◇ X0)) ◇ ((sKf3 ◇ (sKf6 ◇ (X0 ◇ sK1))) ◇ X1)) := superpose eq81 eq213 -- forward demodulation 213,81
  have eq216 (X0 : G) : (X0 ◇ (sKf6 ◇ sKf6)) = X0 := superpose eq69 eq211 -- forward demodulation 211,69
  have eq219 (X0 X1 : G) : sKf3 = ((((sKf6 ◇ (X0 ◇ sK1)) ◇ (sKf6 ◇ (X0 ◇ sK1))) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) := superpose eq127 eq214 -- forward demodulation 214,127
  have eq221 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq81 eq216 -- forward demodulation 216,81
  have eq223 (X0 X1 : G) : sKf3 = ((sKf3 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) := superpose eq81 eq219 -- forward demodulation 219,81
  have eq240 : sK1 = ((sKf3 ◇ sK2) ◇ sKf7) := superpose eq221 eq41 -- superposition 41,221
  have eq472 (X0 : G) : (sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0)) = X0 := superpose eq221 eq131 -- superposition 131,221
  have eq545 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq81 eq472 -- forward demodulation 472,81
  have eq569 : sK0 = (sKf3 ◇ sKf4) := superpose eq11 eq545 -- superposition 545,11
  have eq2339 : sKf3 = ((sKf3 ◇ sKf8) ◇ (sKf7 ◇ sKf5)) := superpose eq19 eq223 -- superposition 223,19
  have eq2468 (X0 X1 : G) : (sKf3 ◇ (X1 ◇ X0)) = (sKf3 ◇ ((sKf3 ◇ (X0 ◇ X1)) ◇ sKf3)) := superpose eq223 eq131 -- superposition 131,223
  have eq2471 (X0 X1 : G) : (sKf3 ◇ (X1 ◇ X0)) = (sKf3 ◇ (sKf3 ◇ (X0 ◇ X1))) := superpose eq221 eq2468 -- forward demodulation 2468,221
  have eq2655 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ X0)) := superpose eq545 eq2471 -- forward demodulation 2471,545
  have eq2774 : (sKf3 ◇ sKf8) = (sKf3 ◇ ((sKf3 ◇ (sKf7 ◇ sKf5)) ◇ sKf3)) := superpose eq2339 eq131 -- superposition 131,2339
  have eq2777 : (sKf3 ◇ sKf8) = (sKf3 ◇ (sKf3 ◇ (sKf7 ◇ sKf5))) := superpose eq2655 eq2774 -- forward demodulation 2774,2655
  have eq2782 : (sKf3 ◇ sKf8) = (sKf7 ◇ sKf5) := superpose eq545 eq2777 -- forward demodulation 2777,545
  have eq3466 (X0 : G) : sKf4 = (((sK2 ◇ sK2) ◇ (sKf3 ◇ sKf8)) ◇ (((X0 ◇ X0) ◇ sK2) ◇ sKf7)) := superpose eq2782 eq29 -- superposition 29,2782
  have eq3503 : sKf4 = (((sK2 ◇ sK2) ◇ (sKf3 ◇ sKf8)) ◇ ((sKf3 ◇ sK2) ◇ sKf7)) := superpose eq81 eq3466 -- forward demodulation 3466,81
  have eq3526 : sKf4 = (((sK2 ◇ sK2) ◇ (sKf3 ◇ sKf8)) ◇ sK1) := superpose eq240 eq3503 -- forward demodulation 3503,240
  have eq3548 : sKf4 = ((sKf3 ◇ (sKf3 ◇ sKf8)) ◇ sK1) := superpose eq81 eq3526 -- forward demodulation 3526,81
  have eq3565 : sKf4 = (sKf8 ◇ sK1) := superpose eq545 eq3548 -- forward demodulation 3548,545
  have eq3596 : (sK1 ◇ sKf8) = (sKf3 ◇ sKf4) := superpose eq3565 eq2655 -- superposition 2655,3565
  have eq3605 : sK0 = (sK1 ◇ sKf8) := superpose eq569 eq3596 -- forward demodulation 3596,569
  have eq3655 : sK0 = sKf9 := superpose eq3605 eq21 -- superposition 21,3605
  subsumption eq3655 eq22

set_option maxHeartbeats 1500000 in
theorem Equation102751108_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation102751108 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  let sKf3 : G := (sK1 ◇ sK1)
  let sKf4 : G := (sKf3 ◇ sK0)
  let sKf5 : G := (sKf4 ◇ sK2)
  let sKf6 : G := (sKf3 ◇ sK1)
  let sKf7 : G := (sKf6 ◇ sK2)
  let sKf8 : G := (sKf5 ◇ sKf7)
  let sKf9 : G := (sK1 ◇ sKf8)
  have eq6 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq7 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ X0)) ◇ ((X1 ◇ X3) ◇ (X2 ◇ X3))) = X0 := mod_symm (h ..)
  have eq8 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 8
  have eq9 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq8 ..) -- reorient equations 8
  have eq10 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 10
  have eq11 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 12
  have eq13 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 14
  have eq15 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 16
  have eq17 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 18
  have eq19 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 20
  have eq21 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sK0 ≠ sKf9 := mod_symm eq6 -- definition folding 6,21,19,17,15,9,13,11,9
  have eq23 (X0 X1 X2 : G) : ((sKf3 ◇ ((X0 ◇ sK1) ◇ X1)) ◇ ((sK1 ◇ X2) ◇ (X0 ◇ X2))) = X1 := superpose eq9 eq7 -- superposition 7,9
  have eq25 (X0 X1 : G) : ((sKf3 ◇ (sKf3 ◇ X0)) ◇ ((sK1 ◇ X1) ◇ (sK1 ◇ X1))) = X0 := superpose eq9 eq7 -- superposition 7,9
  have eq26 (X0 X1 : G) : (((sKf8 ◇ sKf8) ◇ (sKf9 ◇ X0)) ◇ ((sKf8 ◇ X1) ◇ (sK1 ◇ X1))) = X0 := superpose eq21 eq7 -- superposition 7,21
  have eq28 (X0 X1 : G) : (((sK1 ◇ sK1) ◇ (sKf6 ◇ X0)) ◇ ((sK1 ◇ X1) ◇ (sKf3 ◇ X1))) = X0 := superpose eq15 eq7 -- superposition 7,15
  have eq34 (X0 X1 : G) : ((sKf3 ◇ ((X0 ◇ sK1) ◇ X1)) ◇ (sKf3 ◇ (X0 ◇ sK1))) = X1 := superpose eq9 eq7 -- superposition 7,9
  have eq35 (X0 X1 : G) : (((sK1 ◇ sK1) ◇ ((X0 ◇ sK1) ◇ X1)) ◇ (sKf9 ◇ (X0 ◇ sKf8))) = X1 := superpose eq21 eq7 -- superposition 7,21
  have eq37 (X0 X1 : G) : (((sKf3 ◇ sKf3) ◇ ((X0 ◇ sKf3) ◇ X1)) ◇ (sKf6 ◇ (X0 ◇ sK1))) = X1 := superpose eq15 eq7 -- superposition 7,15
  have eq38 (X0 X1 : G) : (((sKf4 ◇ sKf4) ◇ ((X0 ◇ sKf4) ◇ X1)) ◇ (sKf5 ◇ (X0 ◇ sK2))) = X1 := superpose eq13 eq7 -- superposition 7,13
  have eq40 (X0 X1 : G) : (((sKf6 ◇ sKf6) ◇ ((X0 ◇ sKf6) ◇ X1)) ◇ (sKf7 ◇ (X0 ◇ sK2))) = X1 := superpose eq17 eq7 -- superposition 7,17
  have eq44 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((sKf3 ◇ X0) ◇ X1)) ◇ ((X0 ◇ sK0) ◇ sKf4)) = X1 := superpose eq11 eq7 -- superposition 7,11
  have eq45 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((sKf3 ◇ X0) ◇ X1)) ◇ ((X0 ◇ sK1) ◇ sKf6)) = X1 := superpose eq15 eq7 -- superposition 7,15
  have eq49 (X0 X1 : G) : ((sKf3 ◇ ((X0 ◇ sK1) ◇ X1)) ◇ (sKf9 ◇ (X0 ◇ sKf8))) = X1 := superpose eq9 eq35 -- forward demodulation 35,9
  have eq50 (X0 X1 : G) : ((sKf3 ◇ (sKf6 ◇ X0)) ◇ ((sK1 ◇ X1) ◇ (sKf3 ◇ X1))) = X0 := superpose eq9 eq28 -- forward demodulation 28,9
  have eq51 (X0 : G) : sK0 = ((sKf3 ◇ sKf4) ◇ ((sK1 ◇ X0) ◇ (sK1 ◇ X0))) := superpose eq11 eq25 -- superposition 25,11
  have eq53 (X0 : G) : ((sKf3 ◇ (sKf3 ◇ X0)) ◇ (sKf3 ◇ sKf3)) = X0 := superpose eq9 eq25 -- superposition 25,9
  have eq54 (X0 : G) : ((sKf3 ◇ (sKf3 ◇ X0)) ◇ (sKf9 ◇ sKf9)) = X0 := superpose eq21 eq25 -- superposition 25,21
  have eq59 : sK0 = ((sKf3 ◇ sKf4) ◇ (sKf3 ◇ sKf3)) := superpose eq11 eq53 -- superposition 53,11
  have eq73 : sK0 = ((sKf3 ◇ sKf4) ◇ (sKf9 ◇ sKf9)) := superpose eq11 eq54 -- superposition 54,11
  have eq74 : sK1 = ((sKf3 ◇ sKf6) ◇ (sKf9 ◇ sKf9)) := superpose eq15 eq54 -- superposition 54,15
  have eq76 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ X1) ◇ X2)) ◇ ((X1 ◇ (sKf9 ◇ sKf9)) ◇ X0)) = X2 := superpose eq54 eq7 -- superposition 7,54
  have eq83 (X0 : G) : (sKf9 ◇ sKf9) = (((sKf6 ◇ sKf6) ◇ sK1) ◇ ((sKf6 ◇ X0) ◇ (sKf3 ◇ X0))) := superpose eq74 eq7 -- superposition 7,74
  have eq84 (X0 X1 : G) : (((X0 ◇ X0) ◇ (((sKf3 ◇ sKf6) ◇ X0) ◇ X1)) ◇ ((X0 ◇ (sKf9 ◇ sKf9)) ◇ sK1)) = X1 := superpose eq74 eq7 -- superposition 7,74
  have eq100 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ X0)) ◇ (sKf3 ◇ sKf6)) = X0 := superpose eq15 eq34 -- superposition 34,15
  have eq105 : sK2 = ((sKf3 ◇ sKf7) ◇ (sKf3 ◇ sKf6)) := superpose eq17 eq100 -- superposition 100,17
  have eq132 (X0 : G) : sK2 = ((sKf3 ◇ sKf7) ◇ ((sK1 ◇ X0) ◇ (sKf3 ◇ X0))) := superpose eq17 eq50 -- superposition 50,17
  have eq174 (X0 X1 : G) : ((sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sK1) ◇ X1)) ◇ ((sK1 ◇ (sKf9 ◇ sKf9)) ◇ X0)) = X1 := superpose eq54 eq23 -- superposition 23,54
  have eq216 (X0 : G) : (((sKf8 ◇ sKf8) ◇ (sKf9 ◇ X0)) ◇ ((sKf8 ◇ sK1) ◇ sKf3)) = X0 := superpose eq9 eq26 -- superposition 26,9
  have eq327 (X0 : G) : (((sKf3 ◇ sKf3) ◇ ((sK1 ◇ sKf3) ◇ X0)) ◇ (sKf6 ◇ sKf3)) = X0 := superpose eq9 eq37 -- superposition 37,9
  have eq328 (X0 : G) : (((sKf3 ◇ sKf3) ◇ ((sKf3 ◇ sKf3) ◇ X0)) ◇ (sKf6 ◇ sKf6)) = X0 := superpose eq15 eq37 -- superposition 37,15
  have eq344 : (sKf3 ◇ sKf3) = (((sKf4 ◇ sKf4) ◇ sK0) ◇ (sKf5 ◇ (sKf3 ◇ sK2))) := superpose eq59 eq38 -- superposition 38,59
  have eq345 : (sKf9 ◇ sKf9) = (((sKf4 ◇ sKf4) ◇ sK0) ◇ (sKf5 ◇ (sKf3 ◇ sK2))) := superpose eq73 eq38 -- superposition 38,73
  have eq346 (X0 : G) : ((sK1 ◇ X0) ◇ (sK1 ◇ X0)) = (((sKf4 ◇ sKf4) ◇ sK0) ◇ (sKf5 ◇ (sKf3 ◇ sK2))) := superpose eq51 eq38 -- superposition 38,51
  have eq348 (X0 : G) : (((sKf4 ◇ sKf4) ◇ ((sKf6 ◇ sKf4) ◇ X0)) ◇ (sKf5 ◇ sKf7)) = X0 := superpose eq17 eq38 -- superposition 38,17
  have eq354 (X0 : G) : (((sKf4 ◇ sKf4) ◇ ((sKf6 ◇ sKf4) ◇ X0)) ◇ sKf8) = X0 := superpose eq19 eq348 -- forward demodulation 348,19
  have eq372 : (sKf3 ◇ sKf3) = (sKf9 ◇ sKf9) := superpose eq344 eq345 -- superposition 345,344
  have eq385 (X0 : G) : (((sKf9 ◇ sKf9) ◇ ((sK1 ◇ sKf3) ◇ X0)) ◇ (sKf6 ◇ sKf3)) = X0 := superpose eq372 eq327 -- superposition 327,372
  have eq386 (X0 : G) : (((sKf9 ◇ sKf9) ◇ ((sKf9 ◇ sKf9) ◇ X0)) ◇ (sKf6 ◇ sKf6)) = X0 := superpose eq372 eq328 -- superposition 328,372
  have eq399 (X0 X1 : G) : (((sKf9 ◇ sKf9) ◇ ((X0 ◇ sKf3) ◇ X1)) ◇ ((sKf9 ◇ sKf9) ◇ (X0 ◇ sKf3))) = X1 := superpose eq372 eq7 -- superposition 7,372
  have eq464 : (sKf9 ◇ sKf9) = (((sKf6 ◇ sKf6) ◇ sK1) ◇ (sKf7 ◇ (sKf3 ◇ sK2))) := superpose eq74 eq40 -- superposition 40,74
  have eq486 : (sKf7 ◇ (sKf3 ◇ sK2)) = ((sKf3 ◇ (sKf9 ◇ sKf9)) ◇ (sKf9 ◇ ((sKf6 ◇ sKf6) ◇ sKf8))) := superpose eq464 eq49 -- superposition 49,464
  have eq546 : (sKf3 ◇ sKf6) = (((sKf7 ◇ sKf7) ◇ sK2) ◇ ((sKf7 ◇ sK0) ◇ sKf4)) := superpose eq105 eq44 -- superposition 44,105
  have eq548 (X0 : G) : ((sK1 ◇ X0) ◇ (sKf3 ◇ X0)) = (((sKf7 ◇ sKf7) ◇ sK2) ◇ ((sKf7 ◇ sK0) ◇ sKf4)) := superpose eq132 eq44 -- superposition 44,132
  have eq601 (X0 : G) : (sKf9 ◇ sKf9) = ((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ X0) ◇ (((sKf3 ◇ X0) ◇ sK1) ◇ sKf6)) := superpose eq54 eq45 -- superposition 45,54
  have eq695 (X0 : G) : ((sKf6 ◇ X0) ◇ (sKf3 ◇ X0)) = ((sKf3 ◇ (sKf9 ◇ sKf9)) ◇ (sKf9 ◇ ((sKf6 ◇ sKf6) ◇ sKf8))) := superpose eq83 eq49 -- superposition 49,83
  have eq830 (X0 : G) : (sKf3 ◇ sKf3) = ((sK1 ◇ X0) ◇ (sK1 ◇ X0)) := superpose eq344 eq346 -- forward demodulation 346,344
  have eq831 (X0 : G) : ((sK1 ◇ X0) ◇ (sK1 ◇ X0)) = (sKf9 ◇ sKf9) := superpose eq372 eq830 -- forward demodulation 830,372
  have eq854 (X0 X1 : G) : (sK1 ◇ X0) = (((X0 ◇ X0) ◇ (sKf9 ◇ sKf9)) ◇ ((X0 ◇ X1) ◇ (sK1 ◇ X1))) := superpose eq831 eq7 -- superposition 7,831
  have eq942 (X0 : G) : (sKf3 ◇ sKf6) = ((sK1 ◇ X0) ◇ (sKf3 ◇ X0)) := superpose eq546 eq548 -- forward demodulation 548,546
  have eq967 (X0 X1 : G) : (sKf3 ◇ X0) = (((X0 ◇ X0) ◇ (sKf3 ◇ sKf6)) ◇ ((X0 ◇ X1) ◇ (sK1 ◇ X1))) := superpose eq942 eq7 -- superposition 7,942
  have eq1150 (X0 : G) : (sK1 ◇ sKf3) = (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ ((sKf3 ◇ X0) ◇ (sK1 ◇ X0))) := superpose eq372 eq854 -- superposition 854,372
  have eq1331 (X0 : G) : (sKf9 ◇ sKf9) = (((sKf9 ◇ sKf9) ◇ (sKf3 ◇ sKf6)) ◇ ((sKf3 ◇ X0) ◇ (sK1 ◇ X0))) := superpose eq372 eq967 -- superposition 967,372
  have eq1967 : (sK1 ◇ (sKf9 ◇ sKf9)) = ((sK1 ◇ sKf3) ◇ (((sKf9 ◇ sKf9) ◇ sK0) ◇ sKf4)) := superpose eq1150 eq44 -- superposition 44,1150
  have eq2010 : (((sKf9 ◇ sKf9) ◇ sK0) ◇ sKf4) = (((sKf9 ◇ sKf9) ◇ (sK1 ◇ (sKf9 ◇ sKf9))) ◇ (sKf6 ◇ sKf3)) := superpose eq1967 eq385 -- superposition 385,1967
  have eq2447 (X0 : G) : ((((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf6)) ◇ (((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf6)) ◇ X0)) ◇ (sK1 ◇ sK1)) = X0 := superpose eq74 eq84 -- superposition 84,74
  have eq2456 (X0 : G) : ((((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf6)) ◇ (((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf6)) ◇ X0)) ◇ sKf3) = X0 := superpose eq9 eq2447 -- forward demodulation 2447,9
  have eq2941 (X0 : G) : ((sKf6 ◇ X0) ◇ (sKf3 ◇ X0)) = (sKf7 ◇ (sKf3 ◇ sK2)) := superpose eq486 eq695 -- forward demodulation 695,486
  have eq2950 : (sKf3 ◇ sKf4) = (((sKf4 ◇ sKf4) ◇ (sKf7 ◇ (sKf3 ◇ sK2))) ◇ sKf8) := superpose eq2941 eq354 -- superposition 354,2941
  have eq3390 (X0 X1 : G) : (((sKf9 ◇ sKf9) ◇ (X0 ◇ X1)) ◇ ((sKf9 ◇ sKf9) ◇ X0)) = X1 := superpose eq2456 eq399 -- superposition 399,2456
  have eq3403 (X0 : G) : (sK1 ◇ X0) = (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ ((sKf9 ◇ sKf9) ◇ (sK1 ◇ X0))) := superpose eq831 eq3390 -- superposition 3390,831
  have eq3517 (X0 : G) : (sKf3 ◇ sKf6) = (((sKf9 ◇ sKf9) ◇ X0) ◇ ((sKf9 ◇ sKf9) ◇ (sKf3 ◇ (sKf6 ◇ X0)))) := superpose eq100 eq3390 -- superposition 3390,100
  have eq3605 : (sKf9 ◇ sKf9) = (((sKf9 ◇ sKf9) ◇ sK1) ◇ ((sKf9 ◇ sKf9) ◇ (sKf3 ◇ sKf6))) := superpose eq74 eq3390 -- superposition 3390,74
  have eq3623 : sK1 = (((sKf9 ◇ sKf9) ◇ sKf3) ◇ ((sKf9 ◇ sKf9) ◇ sK1)) := superpose eq9 eq3390 -- superposition 3390,9
  have eq3626 : sK1 = (((sKf9 ◇ sKf9) ◇ sKf6) ◇ ((sKf9 ◇ sKf9) ◇ sKf3)) := superpose eq15 eq3390 -- superposition 3390,15
  have eq3627 : sKf3 = (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ ((sKf9 ◇ sKf9) ◇ sKf3)) := superpose eq372 eq3390 -- superposition 3390,372
  have eq6158 (X0 X1 : G) : ((((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ (X0 ◇ X1)) ◇ (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ X0)) = X1 := superpose eq54 eq76 -- superposition 76,54
  have eq6182 (X0 : G) : ((((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ (((sKf3 ◇ (sKf3 ◇ ((sKf9 ◇ sKf9) ◇ sKf3))) ◇ (sKf9 ◇ sKf9)) ◇ X0)) ◇ sKf3) = X0 := superpose eq3627 eq76 -- superposition 76,3627
  have eq6240 (X0 : G) : ((((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ (((sKf9 ◇ sKf9) ◇ sKf3) ◇ X0)) ◇ sKf3) = X0 := superpose eq54 eq6182 -- forward demodulation 6182,54
  have eq6327 : ((sKf9 ◇ sKf9) ◇ sK1) = ((((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ sK1) ◇ sKf3) := superpose eq3623 eq6240 -- superposition 6240,3623
  have eq8613 : sKf9 = (sKf9 ◇ (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ (sKf9 ◇ sKf9))) := superpose eq3390 eq6158 -- superposition 6158,3390
  have eq8619 (X0 : G) : (sK1 ◇ X0) = ((sK1 ◇ X0) ◇ (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ (sKf9 ◇ sKf9))) := superpose eq3403 eq6158 -- superposition 6158,3403
  have eq8622 : sKf3 = (sKf3 ◇ (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ (sKf9 ◇ sKf9))) := superpose eq3627 eq6158 -- superposition 6158,3627
  have eq8799 : ((sKf3 ◇ sKf3) ◇ (sKf9 ◇ sKf9)) = (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ (sKf9 ◇ sKf9)) := superpose eq8622 eq54 -- superposition 54,8622
  have eq8861 : ((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) = (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ (sKf9 ◇ sKf9)) := superpose eq372 eq8799 -- forward demodulation 8799,372
  have eq9248 (X0 : G) : ((sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ (sKf9 ◇ sKf9)))) ◇ sK1) ◇ X0)) ◇ (sK1 ◇ (sKf9 ◇ sKf9))) = X0 := superpose eq8619 eq174 -- superposition 174,8619
  have eq9314 (X0 : G) : ((sKf3 ◇ (((sKf3 ◇ sKf3) ◇ sK1) ◇ X0)) ◇ (sK1 ◇ (sKf9 ◇ sKf9))) = X0 := superpose eq8622 eq9248 -- forward demodulation 9248,8622
  have eq9321 (X0 : G) : ((sKf3 ◇ (((sKf9 ◇ sKf9) ◇ sK1) ◇ X0)) ◇ (sK1 ◇ (sKf9 ◇ sKf9))) = X0 := superpose eq372 eq9314 -- forward demodulation 9314,372
  have eq9325 : ((sKf9 ◇ sKf9) ◇ (sKf3 ◇ sKf6)) = ((sKf3 ◇ (sKf9 ◇ sKf9)) ◇ (sK1 ◇ (sKf9 ◇ sKf9))) := superpose eq3605 eq9321 -- superposition 9321,3605
  have eq9435 : sKf9 = (sKf9 ◇ ((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9))) := superpose eq8861 eq8613 -- superposition 8613,8861
  have eq9437 : sKf9 = (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ (((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) ◇ sKf9)) := superpose eq8861 eq6158 -- superposition 6158,8861
  have eq9535 : ((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) = (((sKf8 ◇ sKf8) ◇ sKf9) ◇ ((sKf8 ◇ sK1) ◇ sKf3)) := superpose eq9435 eq216 -- superposition 216,9435
  have eq9788 : (sKf9 ◇ sKf9) = (((sKf9 ◇ sKf9) ◇ (sKf3 ◇ sKf6)) ◇ ((sKf9 ◇ sKf9) ◇ (sKf3 ◇ sKf6))) := superpose eq9325 eq1331 -- superposition 1331,9325
  have eq9826 (X0 : G) : sKf9 = (sKf9 ◇ (((sKf9 ◇ sKf9) ◇ X0) ◇ ((sKf9 ◇ sKf9) ◇ X0))) := superpose eq9437 eq7 -- superposition 7,9437
  have eq10136 : sKf9 = (sKf9 ◇ (sKf9 ◇ sKf9)) := superpose eq9788 eq9826 -- superposition 9826,9788
  have eq10186 : (sKf9 ◇ sKf9) = (((sKf8 ◇ sKf8) ◇ sKf9) ◇ ((sKf8 ◇ sK1) ◇ sKf3)) := superpose eq10136 eq216 -- superposition 216,10136
  have eq10231 : (sKf9 ◇ sKf9) = ((sKf9 ◇ sKf9) ◇ (sKf9 ◇ sKf9)) := superpose eq9535 eq10186 -- superposition 10186,9535
  have eq10271 : sKf3 = ((sKf9 ◇ sKf9) ◇ ((sKf9 ◇ sKf9) ◇ sKf3)) := superpose eq10231 eq3627 -- superposition 3627,10231
  have eq10601 : sKf3 = (sKf3 ◇ (sKf6 ◇ sKf6)) := superpose eq10271 eq386 -- superposition 386,10271
  have eq10673 : (sKf3 ◇ sKf6) = (((sKf9 ◇ sKf9) ◇ sKf6) ◇ ((sKf9 ◇ sKf9) ◇ sKf3)) := superpose eq10601 eq3517 -- superposition 3517,10601
  have eq10749 : sK1 = (sKf3 ◇ sKf6) := superpose eq3626 eq10673 -- forward demodulation 10673,3626
  have eq10851 : (sKf9 ◇ sKf9) = (((sK1 ◇ sK1) ◇ sKf6) ◇ ((sK1 ◇ sK1) ◇ sKf6)) := superpose eq10749 eq601 -- superposition 601,10749
  have eq10900 : (sKf9 ◇ sKf9) = ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf6)) := superpose eq9 eq10851 -- forward demodulation 10851,9
  have eq10931 : (sK1 ◇ sK1) = (sKf9 ◇ sKf9) := superpose eq10749 eq10900 -- forward demodulation 10900,10749
  have eq10941 : sKf3 = (sKf9 ◇ sKf9) := superpose eq9 eq10931 -- forward demodulation 10931,9
  have eq10953 : sK0 = ((sKf3 ◇ sKf4) ◇ sKf3) := superpose eq10941 eq73 -- superposition 73,10941
  have eq10954 : sK1 = ((sKf3 ◇ sKf6) ◇ sKf3) := superpose eq10941 eq74 -- superposition 74,10941
  have eq11135 : (sKf3 ◇ sK1) = (((sKf3 ◇ sKf3) ◇ sK1) ◇ sKf3) := superpose eq10941 eq6327 -- superposition 6327,10941
  have eq11178 : sKf3 = ((sKf3 ◇ (sKf3 ◇ sKf6)) ◇ (sKf3 ◇ (sKf3 ◇ sKf6))) := superpose eq10941 eq9788 -- superposition 9788,10941
  have eq11180 : sKf9 = (sKf9 ◇ sKf3) := superpose eq10941 eq10136 -- superposition 10136,10941
  have eq11261 : sKf3 = ((sKf3 ◇ sK1) ◇ (sKf3 ◇ sK1)) := superpose eq10749 eq11178 -- forward demodulation 11178,10749
  have eq11294 : (sKf3 ◇ sK1) = (((sKf9 ◇ sKf9) ◇ sK1) ◇ sKf3) := superpose eq372 eq11135 -- forward demodulation 11135,372
  have eq11388 : sK1 = (sK1 ◇ sKf3) := superpose eq10749 eq10954 -- forward demodulation 10954,10749
  have eq11403 : sKf3 = (sKf6 ◇ sKf6) := superpose eq15 eq11261 -- forward demodulation 11261,15
  have eq11430 : (sKf3 ◇ sK1) = ((sKf3 ◇ sK1) ◇ sKf3) := superpose eq10941 eq11294 -- forward demodulation 11294,10941
  have eq11513 : sKf6 = (sKf6 ◇ sKf3) := superpose eq15 eq11430 -- forward demodulation 11430,15
  have eq12226 : (sKf7 ◇ (sKf3 ◇ sK2)) = (sKf3 ◇ (sKf3 ◇ sKf6)) := superpose eq11403 eq2941 -- superposition 2941,11403
  have eq12327 : (sKf3 ◇ sK1) = (sKf7 ◇ (sKf3 ◇ sK2)) := superpose eq10749 eq12226 -- forward demodulation 12226,10749
  have eq12379 : sKf6 = (sKf7 ◇ (sKf3 ◇ sK2)) := superpose eq15 eq12327 -- forward demodulation 12327,15
  have eq12468 : (((sKf9 ◇ sKf9) ◇ sK0) ◇ sKf4) = (((sKf9 ◇ sKf9) ◇ (sK1 ◇ (sKf9 ◇ sKf9))) ◇ sKf6) := superpose eq11513 eq2010 -- superposition 2010,11513
  have eq12574 : ((sKf3 ◇ sK0) ◇ sKf4) = ((sKf3 ◇ (sK1 ◇ sKf3)) ◇ sKf6) := superpose eq10941 eq12468 -- forward demodulation 12468,10941
  have eq12616 : ((sKf3 ◇ sK0) ◇ sKf4) = ((sKf3 ◇ sK1) ◇ sKf6) := superpose eq11388 eq12574 -- forward demodulation 12574,11388
  have eq12640 : (sKf6 ◇ sKf6) = ((sKf3 ◇ sK0) ◇ sKf4) := superpose eq15 eq12616 -- forward demodulation 12616,15
  have eq12657 : (sKf4 ◇ sKf4) = (sKf6 ◇ sKf6) := superpose eq11 eq12640 -- forward demodulation 12640,11
  have eq12667 : sKf3 = (sKf4 ◇ sKf4) := superpose eq11403 eq12657 -- forward demodulation 12657,11403
  have eq13654 : (sKf3 ◇ sKf4) = (((sKf4 ◇ sKf4) ◇ sKf6) ◇ sKf8) := superpose eq12379 eq2950 -- superposition 2950,12379
  have eq13718 : (sKf3 ◇ sKf4) = ((sKf3 ◇ sKf6) ◇ sKf8) := superpose eq12667 eq13654 -- forward demodulation 13654,12667
  have eq13745 : (sK1 ◇ sKf8) = (sKf3 ◇ sKf4) := superpose eq10749 eq13718 -- forward demodulation 13718,10749
  have eq13750 : sKf9 = (sKf3 ◇ sKf4) := superpose eq21 eq13745 -- forward demodulation 13745,21
  have eq13767 : sK0 = (sKf9 ◇ sKf3) := superpose eq13750 eq10953 -- superposition 10953,13750
  have eq13950 : sK0 = sKf9 := superpose eq13767 eq11180 -- superposition 11180,13767
  subsumption eq13950 eq22

set_option maxHeartbeats 1500000 in
theorem Equation105881069_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation105881069 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  let sKf3 : G := (sK1 ◇ sK1)
  let sKf4 : G := (sKf3 ◇ sK0)
  let sKf5 : G := (sKf4 ◇ sK2)
  let sKf6 : G := (sKf3 ◇ sK1)
  let sKf7 : G := (sKf6 ◇ sK2)
  let sKf8 : G := (sKf5 ◇ sKf7)
  let sKf9 : G := (sK1 ◇ sKf8)
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ X1) ◇ (((X3 ◇ X3) ◇ X2) ◇ X1)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 8
  have eq9 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq8 ..) -- reorient equations 8
  have eq10 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 10
  have eq11 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 12
  have eq13 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 14
  have eq15 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 16
  have eq17 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 18
  have eq19 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 20
  have eq21 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sK0 ≠ sKf9 := mod_symm eq7 -- definition folding 7,21,19,17,15,9,13,11,9
  have eq23 (X0 X1 X2 : G) : (((sKf3 ◇ (X0 ◇ X1)) ◇ sK1) ◇ (((X2 ◇ X2) ◇ X0) ◇ sK1)) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq24 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X4) ◇ X3) ◇ X2) = ((((X1 ◇ X1) ◇ X0) ◇ X1) ◇ (((X5 ◇ X5) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ X2)) ◇ X1)) := superpose eq6 eq6 -- superposition 6,6
  have eq25 (X0 X1 : G) : sK1 = ((((X0 ◇ X0) ◇ sKf3) ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ X0)) := superpose eq9 eq6 -- superposition 6,9
  have eq26 (X0 X1 : G) : sKf8 = ((((X0 ◇ X0) ◇ sKf9) ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ X0)) := superpose eq21 eq6 -- superposition 6,21
  have eq27 (X0 X1 : G) : sK0 = ((((X0 ◇ X0) ◇ sKf4) ◇ X0) ◇ (((X1 ◇ X1) ◇ sKf3) ◇ X0)) := superpose eq11 eq6 -- superposition 6,11
  have eq29 (X0 X1 : G) : sK2 = ((((X0 ◇ X0) ◇ sKf5) ◇ X0) ◇ (((X1 ◇ X1) ◇ sKf4) ◇ X0)) := superpose eq13 eq6 -- superposition 6,13
  have eq30 (X0 X1 : G) : sKf7 = ((((X0 ◇ X0) ◇ sKf8) ◇ X0) ◇ (((X1 ◇ X1) ◇ sKf5) ◇ X0)) := superpose eq19 eq6 -- superposition 6,19
  have eq31 (X0 X1 : G) : sK2 = ((((X0 ◇ X0) ◇ sKf7) ◇ X0) ◇ (((X1 ◇ X1) ◇ sKf6) ◇ X0)) := superpose eq17 eq6 -- superposition 6,17
  have eq32 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X0) ◇ ((sKf3 ◇ X1) ◇ X0)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq33 (X0 X1 X2 : G) : (((((((X1 ◇ X1) ◇ X0) ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ X0)) ◇ (X0 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X0) ◇ X0)) ◇ X0) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq36 (X0 : G) : sK1 = (((sKf3 ◇ sKf3) ◇ sK1) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK1)) := superpose eq9 eq23 -- superposition 23,9
  have eq39 (X0 : G) : sK1 = (((sKf3 ◇ sKf6) ◇ sK1) ◇ (((X0 ◇ X0) ◇ sKf3) ◇ sK1)) := superpose eq15 eq23 -- superposition 23,15
  have eq42 (X0 : G) : sK2 = (((sKf3 ◇ sKf7) ◇ sK1) ◇ (((X0 ◇ X0) ◇ sKf6) ◇ sK1)) := superpose eq17 eq23 -- superposition 23,17
  have eq43 (X0 X1 : G) : (((sKf3 ◇ (X0 ◇ X1)) ◇ sK1) ◇ ((sKf3 ◇ X0) ◇ sK1)) = X1 := superpose eq9 eq23 -- superposition 23,9
  have eq45 : sK1 = (((sKf3 ◇ sKf3) ◇ sK1) ◇ ((sKf3 ◇ sK1) ◇ sK1)) := superpose eq9 eq36 -- superposition 36,9
  have eq50 : sK1 = (((sKf3 ◇ sKf3) ◇ sK1) ◇ (sKf6 ◇ sK1)) := superpose eq15 eq45 -- forward demodulation 45,15
  have eq68 : sK1 = (((sKf3 ◇ sKf6) ◇ sK1) ◇ ((sKf3 ◇ sKf3) ◇ sK1)) := superpose eq9 eq39 -- superposition 39,9
  have eq85 : sK2 = (((sKf3 ◇ sKf7) ◇ sK1) ◇ ((sKf3 ◇ sKf6) ◇ sK1)) := superpose eq9 eq42 -- superposition 42,9
  have eq91 (X0 X1 X2 : G) : (((X2 ◇ X2) ◇ X1) ◇ sK1) = (((sKf3 ◇ X0) ◇ sK1) ◇ ((sKf3 ◇ ((sKf3 ◇ (X1 ◇ X0)) ◇ sK1)) ◇ sK1)) := superpose eq23 eq43 -- superposition 43,23
  have eq99 (X0 X1 : G) : (((sKf3 ◇ X0) ◇ sK1) ◇ ((sKf3 ◇ ((sKf3 ◇ (X1 ◇ X0)) ◇ sK1)) ◇ sK1)) = ((sKf3 ◇ X1) ◇ sK1) := superpose eq43 eq43 -- superposition 43,43
  have eq130 (X1 X2 : G) : (((X2 ◇ X2) ◇ X1) ◇ sK1) = ((sKf3 ◇ X1) ◇ sK1) := superpose eq99 eq91 -- forward demodulation 91,99
  have eq211 (X0 : G) : sK1 = ((((X0 ◇ X0) ◇ sKf3) ◇ X0) ◇ ((sKf3 ◇ sK1) ◇ X0)) := superpose eq9 eq25 -- superposition 25,9
  have eq227 (X0 : G) : sK1 = ((((X0 ◇ X0) ◇ sKf3) ◇ X0) ◇ (sKf6 ◇ X0)) := superpose eq15 eq211 -- forward demodulation 211,15
  have eq232 (X0 : G) : sKf8 = ((((X0 ◇ X0) ◇ sKf9) ◇ X0) ◇ ((sKf3 ◇ sK1) ◇ X0)) := superpose eq9 eq26 -- superposition 26,9
  have eq247 (X0 : G) : sKf8 = ((((X0 ◇ X0) ◇ sKf9) ◇ X0) ◇ (sKf6 ◇ X0)) := superpose eq15 eq232 -- forward demodulation 232,15
  have eq254 (X0 X1 X2 : G) : (sKf6 ◇ X1) = ((((X0 ◇ X0) ◇ sK1) ◇ X0) ◇ (((X2 ◇ X2) ◇ (((X1 ◇ X1) ◇ sKf3) ◇ X1)) ◇ X0)) := superpose eq227 eq6 -- superposition 6,227
  have eq284 (X0 : G) : sK0 = ((((X0 ◇ X0) ◇ sKf4) ◇ X0) ◇ ((sKf3 ◇ sKf3) ◇ X0)) := superpose eq9 eq27 -- superposition 27,9
  have eq328 (X0 : G) : sK2 = ((((X0 ◇ X0) ◇ sKf5) ◇ X0) ◇ ((sKf3 ◇ sKf4) ◇ X0)) := superpose eq9 eq29 -- superposition 29,9
  have eq347 (X0 : G) : sKf7 = ((((X0 ◇ X0) ◇ sKf8) ◇ X0) ◇ ((sKf3 ◇ sKf5) ◇ X0)) := superpose eq9 eq30 -- superposition 30,9
  have eq365 (X0 : G) : sK2 = ((((X0 ◇ X0) ◇ sKf7) ◇ X0) ◇ ((sKf3 ◇ sKf6) ◇ X0)) := superpose eq9 eq31 -- superposition 31,9
  have eq382 (X0 X1 X2 X3 X4 : G) : (((X4 ◇ X4) ◇ X3) ◇ X2) = ((((X1 ◇ X1) ◇ X0) ◇ X1) ◇ ((sKf3 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ X2)) ◇ X1)) := superpose eq6 eq32 -- superposition 32,6
  have eq393 (X0 X1 X2 : G) : (((X2 ◇ X2) ◇ sKf6) ◇ X1) = ((((X0 ◇ X0) ◇ sK2) ◇ X0) ◇ ((sKf3 ◇ (((X1 ◇ X1) ◇ sKf7) ◇ X1)) ◇ X0)) := superpose eq31 eq32 -- superposition 32,31
  have eq395 (X0 X1 X2 : G) : (((X2 ◇ X2) ◇ sKf5) ◇ X1) = ((((X0 ◇ X0) ◇ sKf7) ◇ X0) ◇ ((sKf3 ◇ (((X1 ◇ X1) ◇ sKf8) ◇ X1)) ◇ X0)) := superpose eq30 eq32 -- superposition 32,30
  have eq397 (X0 X1 X2 : G) : (((X2 ◇ X2) ◇ sK1) ◇ X1) = ((((X0 ◇ X0) ◇ sKf8) ◇ X0) ◇ ((sKf3 ◇ (((X1 ◇ X1) ◇ sKf9) ◇ X1)) ◇ X0)) := superpose eq26 eq32 -- superposition 32,26
  have eq404 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ X0) ◇ X1) ◇ ((sKf3 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ X2)) ◇ X1)) = ((sKf3 ◇ X3) ◇ X2) := superpose eq32 eq32 -- superposition 32,32
  have eq408 (X0 X1 : G) : ((sKf3 ◇ sKf5) ◇ X1) = ((((X0 ◇ X0) ◇ sKf7) ◇ X0) ◇ ((sKf3 ◇ (((X1 ◇ X1) ◇ sKf8) ◇ X1)) ◇ X0)) := superpose eq347 eq32 -- superposition 32,347
  have eq409 (X0 X1 : G) : ((sKf3 ◇ sKf6) ◇ X1) = ((((X0 ◇ X0) ◇ sK2) ◇ X0) ◇ ((sKf3 ◇ (((X1 ◇ X1) ◇ sKf7) ◇ X1)) ◇ X0)) := superpose eq365 eq32 -- superposition 32,365
  have eq414 (X0 X1 : G) : (sKf6 ◇ X1) = ((((X0 ◇ X0) ◇ sKf8) ◇ X0) ◇ ((sKf3 ◇ (((X1 ◇ X1) ◇ sKf9) ◇ X1)) ◇ X0)) := superpose eq247 eq32 -- superposition 32,247
  have eq444 (X0 X1 X2 X3 X4 : G) : ((sKf3 ◇ X3) ◇ X2) = ((((X1 ◇ X1) ◇ X0) ◇ X1) ◇ (((X4 ◇ X4) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ X2)) ◇ X1)) := superpose eq32 eq6 -- superposition 6,32
  have eq450 (X1 X2 : G) : (((X2 ◇ X2) ◇ sK1) ◇ X1) = (sKf6 ◇ X1) := superpose eq414 eq397 -- forward demodulation 397,414
  have eq452 (X1 X2 : G) : (((X2 ◇ X2) ◇ sKf5) ◇ X1) = ((sKf3 ◇ sKf5) ◇ X1) := superpose eq408 eq395 -- forward demodulation 395,408
  have eq454 (X1 X2 : G) : (((X2 ◇ X2) ◇ sKf6) ◇ X1) = ((sKf3 ◇ sKf6) ◇ X1) := superpose eq409 eq393 -- forward demodulation 393,409
  have eq465 (X2 X3 X4 : G) : (((X4 ◇ X4) ◇ X3) ◇ X2) = ((sKf3 ◇ X3) ◇ X2) := superpose eq404 eq382 -- forward demodulation 382,404
  have eq466 (X0 X1 : G) : (sKf6 ◇ X1) = (((sKf6 ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK1) ◇ X1) := superpose eq450 eq450 -- superposition 450,450
  have eq478 : sK1 = (sKf6 ◇ (sKf6 ◇ sK1)) := superpose eq450 eq50 -- superposition 50,450
  have eq488 (X0 X1 : G) : sK1 = ((((X1 ◇ X1) ◇ sKf3) ◇ X1) ◇ (((sKf6 ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK1) ◇ X1)) := superpose eq450 eq25 -- superposition 25,450
  have eq551 (X0 X1 : G) : sK1 = (((sKf3 ◇ sKf3) ◇ X1) ◇ (((sKf6 ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK1) ◇ X1)) := superpose eq465 eq488 -- forward demodulation 488,465
  have eq565 (X0 X1 : G) : sK1 = ((sKf3 ◇ X1) ◇ (((sKf6 ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK1) ◇ X1)) := superpose eq465 eq551 -- forward demodulation 551,465
  have eq567 (X1 : G) : sK1 = ((sKf3 ◇ X1) ◇ (sKf6 ◇ X1)) := superpose eq466 eq565 -- forward demodulation 565,466
  have eq583 : sK1 = ((sKf3 ◇ (sKf6 ◇ sK1)) ◇ sK1) := superpose eq478 eq567 -- superposition 567,478
  have eq592 : (sK1 ◇ sK1) = ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sK1) := superpose eq567 eq130 -- superposition 130,567
  have eq605 : sKf3 = ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sK1) := superpose eq9 eq592 -- forward demodulation 592,9
  have eq641 : sKf3 = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sK1)) := superpose eq605 eq43 -- superposition 43,605
  have eq659 : sK1 = (sK1 ◇ ((sKf3 ◇ sKf6) ◇ sK1)) := superpose eq583 eq43 -- superposition 43,583
  have eq681 : sK1 = (sKf3 ◇ (sKf6 ◇ ((sKf3 ◇ sKf6) ◇ sK1))) := superpose eq641 eq567 -- superposition 567,641
  have eq867 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X3) = ((((X4 ◇ X4) ◇ sK1) ◇ X4) ◇ (((X5 ◇ X5) ◇ (((X3 ◇ X3) ◇ ((sKf3 ◇ X0) ◇ sK1)) ◇ X3)) ◇ X4)) := superpose eq130 eq24 -- superposition 24,130
  have eq1092 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X3) = ((sKf3 ◇ (sKf3 ◇ X0)) ◇ X3) := superpose eq444 eq867 -- forward demodulation 867,444
  have eq1213 (X0 X2 X3 : G) : ((sKf3 ◇ (sKf3 ◇ X0)) ◇ X3) = ((sKf3 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X3) := superpose eq465 eq1092 -- forward demodulation 1092,465
  have eq1558 : ((sKf3 ◇ sKf6) ◇ sK1) = ((sK1 ◇ sK1) ◇ ((sKf3 ◇ sKf6) ◇ sK1)) := superpose eq681 eq43 -- superposition 43,681
  have eq1576 : ((sKf3 ◇ sKf6) ◇ sK1) = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ sK1)) := superpose eq9 eq1558 -- forward demodulation 1558,9
  have eq1581 : sKf3 = ((sKf3 ◇ sKf6) ◇ sK1) := superpose eq641 eq1576 -- forward demodulation 1576,641
  have eq1587 : sK1 = (sKf3 ◇ ((sKf3 ◇ sKf3) ◇ sK1)) := superpose eq1581 eq68 -- superposition 68,1581
  have eq1588 : sK2 = (((sKf3 ◇ sKf7) ◇ sK1) ◇ sKf3) := superpose eq1581 eq85 -- superposition 85,1581
  have eq1589 : sKf3 = (sKf3 ◇ sKf3) := superpose eq1581 eq641 -- superposition 641,1581
  have eq1590 : sK1 = (sK1 ◇ sKf3) := superpose eq1581 eq659 -- superposition 659,1581
  have eq1592 (X0 : G) : (((sKf3 ◇ (sKf6 ◇ X0)) ◇ sK1) ◇ sKf3) = X0 := superpose eq1581 eq43 -- superposition 43,1581
  have eq1595 (X0 X1 X2 X3 : G) : ((((X2 ◇ X2) ◇ sK1) ◇ X2) ◇ (((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ sKf3) ◇ X1)) ◇ X2)) = (((X0 ◇ X0) ◇ (sKf3 ◇ sKf6)) ◇ X1) := superpose eq1581 eq24 -- superposition 24,1581
  have eq1604 (X1 X2 X3 : G) : ((((X2 ◇ X2) ◇ sK1) ◇ X2) ◇ (((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ sKf3) ◇ X1)) ◇ X2)) = ((sKf3 ◇ (sKf3 ◇ sKf6)) ◇ X1) := superpose eq465 eq1595 -- forward demodulation 1595,465
  have eq1607 : sK1 = (sKf3 ◇ (sKf3 ◇ sK1)) := superpose eq1589 eq1587 -- forward demodulation 1587,1589
  have eq1612 (X1 : G) : (sKf6 ◇ X1) = ((sKf3 ◇ (sKf3 ◇ sKf6)) ◇ X1) := superpose eq254 eq1604 -- forward demodulation 1604,254
  have eq1613 : sK1 = (sKf3 ◇ sKf6) := superpose eq15 eq1607 -- forward demodulation 1607,15
  have eq1662 : sK0 = (((sKf3 ◇ sKf4) ◇ sKf3) ◇ (sKf3 ◇ sKf3)) := superpose eq1589 eq284 -- superposition 284,1589
  have eq1670 : sKf3 = (((sKf3 ◇ sKf3) ◇ sK1) ◇ (sKf3 ◇ sK1)) := superpose eq1589 eq43 -- superposition 43,1589
  have eq1675 : sKf3 = (sKf6 ◇ (sKf3 ◇ sK1)) := superpose eq450 eq1670 -- forward demodulation 1670,450
  have eq1680 : sK0 = (((sKf3 ◇ sKf4) ◇ sKf3) ◇ sKf3) := superpose eq1589 eq1662 -- forward demodulation 1662,1589
  have eq1706 : sKf3 = (sKf6 ◇ sKf6) := superpose eq15 eq1675 -- forward demodulation 1675,15
  have eq1740 (X0 X1 : G) : sKf3 = ((((X0 ◇ X0) ◇ sK1) ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ X0)) := superpose eq1590 eq6 -- superposition 6,1590
  have eq1741 (X0 : G) : sKf3 = ((((X0 ◇ X0) ◇ sK1) ◇ X0) ◇ (sKf6 ◇ X0)) := superpose eq450 eq1740 -- forward demodulation 1740,450
  have eq1748 (X0 : G) : sKf3 = ((sKf6 ◇ X0) ◇ (sKf6 ◇ X0)) := superpose eq450 eq1741 -- forward demodulation 1741,450
  have eq1847 (X0 : G) : sKf6 = ((((X0 ◇ X0) ◇ sKf3) ◇ X0) ◇ ((sKf3 ◇ sKf6) ◇ X0)) := superpose eq1706 eq32 -- superposition 32,1706
  have eq1848 : sKf6 = (((sKf3 ◇ sKf3) ◇ sK1) ◇ ((sKf3 ◇ sKf6) ◇ sK1)) := superpose eq1706 eq43 -- superposition 43,1706
  have eq1853 : sKf6 = (sKf6 ◇ ((sKf3 ◇ sKf6) ◇ sK1)) := superpose eq450 eq1848 -- forward demodulation 1848,450
  have eq1854 (X0 : G) : sKf6 = ((((X0 ◇ X0) ◇ sKf3) ◇ X0) ◇ (sK1 ◇ X0)) := superpose eq1613 eq1847 -- forward demodulation 1847,1613
  have eq1879 : sKf6 = (sKf6 ◇ sKf3) := superpose eq1581 eq1853 -- forward demodulation 1853,1581
  have eq1880 (X0 : G) : sKf6 = (((sKf3 ◇ sKf3) ◇ X0) ◇ (sK1 ◇ X0)) := superpose eq465 eq1854 -- forward demodulation 1854,465
  have eq1894 (X0 : G) : sKf6 = ((sKf3 ◇ X0) ◇ (sK1 ◇ X0)) := superpose eq465 eq1880 -- forward demodulation 1880,465
  have eq1912 (X0 : G) : sKf3 = ((((X0 ◇ X0) ◇ sKf6) ◇ X0) ◇ ((sKf3 ◇ sKf6) ◇ X0)) := superpose eq1879 eq32 -- superposition 32,1879
  have eq1919 (X0 : G) : sKf3 = ((((X0 ◇ X0) ◇ sKf6) ◇ X0) ◇ (sK1 ◇ X0)) := superpose eq1613 eq1912 -- forward demodulation 1912,1613
  have eq1927 (X0 : G) : sKf3 = (((sKf3 ◇ sKf6) ◇ X0) ◇ (sK1 ◇ X0)) := superpose eq454 eq1919 -- forward demodulation 1919,454
  have eq1931 (X0 : G) : sKf3 = ((sK1 ◇ X0) ◇ (sK1 ◇ X0)) := superpose eq1613 eq1927 -- forward demodulation 1927,1613
  have eq2395 : sKf3 = (sKf7 ◇ sKf7) := superpose eq17 eq1748 -- superposition 1748,17
  have eq2444 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (sKf6 ◇ X1)) ◇ X2) = ((((X3 ◇ X3) ◇ (sKf6 ◇ X1)) ◇ X3) ◇ (((X4 ◇ X4) ◇ (((X2 ◇ X2) ◇ sKf3) ◇ X2)) ◇ X3)) := superpose eq1748 eq24 -- superposition 24,1748
  have eq2453 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (sKf6 ◇ X1)) ◇ X2) = ((((X3 ◇ X3) ◇ (sKf6 ◇ X1)) ◇ X3) ◇ ((sKf3 ◇ (((X2 ◇ X2) ◇ sKf3) ◇ X2)) ◇ X3)) := superpose eq465 eq2444 -- forward demodulation 2444,465
  have eq2483 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (sKf6 ◇ X1)) ◇ X2) = ((((X3 ◇ X3) ◇ (sKf6 ◇ X1)) ◇ X3) ◇ ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X2)) ◇ X3)) := superpose eq465 eq2453 -- forward demodulation 2453,465
  have eq2498 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (sKf6 ◇ X1)) ◇ X2) = ((((X3 ◇ X3) ◇ (sKf6 ◇ X1)) ◇ X3) ◇ ((sKf3 ◇ (sKf3 ◇ X2)) ◇ X3)) := superpose eq1213 eq2483 -- forward demodulation 2483,1213
  have eq2504 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (sKf6 ◇ X1)) ◇ X2) = (((sKf3 ◇ (sKf6 ◇ X1)) ◇ X3) ◇ ((sKf3 ◇ (sKf3 ◇ X2)) ◇ X3)) := superpose eq465 eq2498 -- forward demodulation 2498,465
  have eq2507 (X1 X2 X3 : G) : ((sKf3 ◇ (sKf6 ◇ X1)) ◇ X2) = (((sKf3 ◇ (sKf6 ◇ X1)) ◇ X3) ◇ ((sKf3 ◇ (sKf3 ◇ X2)) ◇ X3)) := superpose eq465 eq2504 -- forward demodulation 2504,465
  have eq2551 : sKf7 = (((sKf3 ◇ sKf3) ◇ sK1) ◇ ((sKf3 ◇ sKf7) ◇ sK1)) := superpose eq2395 eq43 -- superposition 43,2395
  have eq2556 : sKf7 = (sKf6 ◇ ((sKf3 ◇ sKf7) ◇ sK1)) := superpose eq450 eq2551 -- forward demodulation 2551,450
  have eq2771 : sKf6 = ((sKf3 ◇ sKf8) ◇ sKf9) := superpose eq21 eq1894 -- superposition 1894,21
  have eq2984 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ X0) ◇ X1) ◇ (((X4 ◇ X4) ◇ ((((((X2 ◇ X2) ◇ X3) ◇ X3) ◇ (((X2 ◇ X2) ◇ X3) ◇ X3)) ◇ (X3 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X3) ◇ X3))) ◇ X1)) = X3 := superpose eq33 eq6 -- superposition 6,33
  have eq2985 (X2 X3 : G) : ((sKf3 ◇ X3) ◇ (((X2 ◇ X2) ◇ X3) ◇ X3)) = X3 := superpose eq444 eq2984 -- forward demodulation 2984,444
  have eq3097 (X3 : G) : ((sKf3 ◇ X3) ◇ ((sKf3 ◇ X3) ◇ X3)) = X3 := superpose eq465 eq2985 -- forward demodulation 2985,465
  have eq3581 : sKf3 = (sKf9 ◇ sKf9) := superpose eq21 eq1931 -- superposition 1931,21
  have eq3736 : sKf7 = (((sKf3 ◇ sKf8) ◇ sKf9) ◇ ((sKf3 ◇ sKf5) ◇ sKf9)) := superpose eq3581 eq347 -- superposition 347,3581
  have eq3752 : sKf7 = (sKf6 ◇ ((sKf3 ◇ sKf5) ◇ sKf9)) := superpose eq2771 eq3736 -- forward demodulation 3736,2771
  have eq3838 (X0 X1 : G) : ((((X0 ◇ X0) ◇ sKf7) ◇ X0) ◇ (((X1 ◇ X1) ◇ sKf6) ◇ X0)) = ((sKf3 ◇ sKf7) ◇ sK1) := superpose eq2556 eq6 -- superposition 6,2556
  have eq3839 : sK2 = ((sKf3 ◇ sKf7) ◇ sK1) := superpose eq31 eq3838 -- forward demodulation 3838,31
  have eq3856 : sK2 = (sK2 ◇ sKf3) := superpose eq3839 eq1588 -- superposition 1588,3839
  have eq3883 (X0 : G) : sKf3 = (((((((X0 ◇ X0) ◇ sK2) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK2) ◇ sK2)) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK2) ◇ sK2)) ◇ sK2) := superpose eq3856 eq33 -- superposition 33,3856
  have eq3893 (X0 : G) : sKf3 = (((sKf3 ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK2) ◇ sK2)) ◇ sK2) := superpose eq465 eq3883 -- forward demodulation 3883,465
  have eq3897 : sKf3 = (((sKf3 ◇ sK2) ◇ ((sKf3 ◇ sK2) ◇ sK2)) ◇ sK2) := superpose eq465 eq3893 -- forward demodulation 3893,465
  have eq3899 : sKf3 = (sK2 ◇ sK2) := superpose eq3097 eq3897 -- forward demodulation 3897,3097
  have eq3945 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ sK2) ◇ X1) = ((((X2 ◇ X2) ◇ sK2) ◇ X2) ◇ (((X3 ◇ X3) ◇ (((X1 ◇ X1) ◇ sKf3) ◇ X1)) ◇ X2)) := superpose eq3899 eq24 -- superposition 24,3899
  have eq3954 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ sK2) ◇ X1) = ((((X2 ◇ X2) ◇ sK2) ◇ X2) ◇ ((sKf3 ◇ (((X1 ◇ X1) ◇ sKf3) ◇ X1)) ◇ X2)) := superpose eq465 eq3945 -- forward demodulation 3945,465
  have eq3980 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ sK2) ◇ X1) = ((((X2 ◇ X2) ◇ sK2) ◇ X2) ◇ ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X1)) ◇ X2)) := superpose eq465 eq3954 -- forward demodulation 3954,465
  have eq3991 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ sK2) ◇ X1) = ((((X2 ◇ X2) ◇ sK2) ◇ X2) ◇ ((sKf3 ◇ (sKf3 ◇ X1)) ◇ X2)) := superpose eq1213 eq3980 -- forward demodulation 3980,1213
  have eq3996 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ sK2) ◇ X1) = (((sKf3 ◇ sK2) ◇ X2) ◇ ((sKf3 ◇ (sKf3 ◇ X1)) ◇ X2)) := superpose eq465 eq3991 -- forward demodulation 3991,465
  have eq3997 (X1 X2 : G) : ((sKf3 ◇ sK2) ◇ X1) = (((sKf3 ◇ sK2) ◇ X2) ◇ ((sKf3 ◇ (sKf3 ◇ X1)) ◇ X2)) := superpose eq465 eq3996 -- forward demodulation 3996,465
  have eq4321 (X0 X1 : G) : ((((X0 ◇ X0) ◇ sKf7) ◇ X0) ◇ (((X1 ◇ X1) ◇ sKf6) ◇ X0)) = ((sKf3 ◇ sKf5) ◇ sKf9) := superpose eq3752 eq6 -- superposition 6,3752
  have eq4322 : sK2 = ((sKf3 ◇ sKf5) ◇ sKf9) := superpose eq31 eq4321 -- forward demodulation 4321,31
  have eq4342 : sKf9 = (((sKf3 ◇ sK2) ◇ sK1) ◇ ((sKf3 ◇ (sKf3 ◇ sKf5)) ◇ sK1)) := superpose eq4322 eq43 -- superposition 43,4322
  have eq4347 : sKf9 = ((sKf3 ◇ sK2) ◇ sKf5) := superpose eq3997 eq4342 -- forward demodulation 4342,3997
  have eq4877 (X0 : G) : (((sKf3 ◇ (sKf6 ◇ X0)) ◇ sK1) ◇ ((sKf3 ◇ (sKf3 ◇ (sKf3 ◇ sKf6))) ◇ sK1)) = X0 := superpose eq1612 eq43 -- superposition 43,1612
  have eq4882 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ X0)) ◇ (sKf3 ◇ sKf6)) = X0 := superpose eq2507 eq4877 -- forward demodulation 4877,2507
  have eq4945 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ X0)) ◇ sK1) = X0 := superpose eq1613 eq4882 -- forward demodulation 4882,1613
  have eq5045 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq4945 eq1592 -- superposition 1592,4945
  have eq5141 : sK0 = ((sKf3 ◇ sKf4) ◇ sKf3) := superpose eq5045 eq1680 -- superposition 1680,5045
  have eq5168 : sK2 = ((((sKf3 ◇ sKf3) ◇ sKf5) ◇ sKf3) ◇ (sKf3 ◇ sKf4)) := superpose eq5045 eq328 -- superposition 328,5045
  have eq5271 : sK2 = (((sKf3 ◇ sKf5) ◇ sKf3) ◇ (sKf3 ◇ sKf4)) := superpose eq452 eq5168 -- forward demodulation 5168,452
  have eq5294 : sK0 = (sKf3 ◇ sKf4) := superpose eq5045 eq5141 -- forward demodulation 5141,5045
  have eq5353 : sK2 = ((sKf3 ◇ sKf5) ◇ (sKf3 ◇ sKf4)) := superpose eq5045 eq5271 -- forward demodulation 5271,5045
  have eq5402 : sK2 = ((sKf3 ◇ sKf5) ◇ sK0) := superpose eq5294 eq5353 -- forward demodulation 5353,5294
  have eq5883 : sK0 = (((sKf3 ◇ sK2) ◇ sK1) ◇ ((sKf3 ◇ (sKf3 ◇ sKf5)) ◇ sK1)) := superpose eq5402 eq43 -- superposition 43,5402
  have eq5888 : sK0 = ((sKf3 ◇ sK2) ◇ sKf5) := superpose eq3997 eq5883 -- forward demodulation 5883,3997
  have eq6228 : sK0 = sKf9 := superpose eq5888 eq4347 -- superposition 4347,5888
  subsumption eq6228 eq22

set_option maxHeartbeats 1500000 in
theorem Equation110520442_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation110520442 G) : Equation42323216 G := by
  have h11 : Equation11 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    let sKf2 : G := (sK1 ◇ sK1)
    let sKf3 : G := (sK0 ◇ sKf2)
    have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X2 ◇ X3)))) ◇ ((X3 ◇ X2) ◇ X2)) = X0 := mod_symm (h ..)
    have eq7 : sK0 ≠ (sK0 ◇ (sK1 ◇ sK1)) := mod_symm nh
    have eq8 : sKf2 = (sK1 ◇ sK1) := rfl -- local definition 8
    have eq9 : (sK1 ◇ sK1) = sKf2 := mod_symm (eq8 ..) -- reorient equations 8
    have eq10 : sKf3 = (sK0 ◇ sKf2) := rfl -- local definition 10
    have eq11 : (sK0 ◇ sKf2) = sKf3 := mod_symm (eq10 ..) -- reorient equations 10
    have eq12 : sK0 ≠ sKf3 := mod_symm eq7 -- definition folding 7,11,9
    have eq18 (X0 X1 : G) : (((X0 ◇ X0) ◇ (sK1 ◇ (X1 ◇ sKf2))) ◇ (sKf2 ◇ sK1)) = X1 := superpose eq9 eq6 -- superposition 6,9
    have eq21 (X0 : G) : ((sKf2 ◇ (sK1 ◇ (X0 ◇ sKf2))) ◇ (sKf2 ◇ sK1)) = X0 := superpose eq9 eq18 -- superposition 18,9
    have eq22 (X0 : G) : sK0 = (((X0 ◇ X0) ◇ (sK1 ◇ sKf3)) ◇ (sKf2 ◇ sK1)) := superpose eq11 eq18 -- superposition 18,11
    have eq27 (X0 X1 : G) : (sKf2 ◇ (sK1 ◇ (X0 ◇ sKf2))) = (((X1 ◇ X1) ◇ (sKf2 ◇ X0)) ◇ ((sK1 ◇ sKf2) ◇ sKf2)) := superpose eq21 eq6 -- superposition 6,21
    have eq35 (X0 X1 : G) : (((X0 ◇ X0) ◇ (sKf2 ◇ sK0)) ◇ ((sK1 ◇ sKf2) ◇ sKf2)) = ((X1 ◇ X1) ◇ (sK1 ◇ sKf3)) := superpose eq22 eq6 -- superposition 6,22
    have eq38 (X1 : G) : (sKf2 ◇ (sK1 ◇ (sK0 ◇ sKf2))) = ((X1 ◇ X1) ◇ (sK1 ◇ sKf3)) := superpose eq27 eq35 -- forward demodulation 35,27
    have eq39 (X1 : G) : (sKf2 ◇ (sK1 ◇ sKf3)) = ((X1 ◇ X1) ◇ (sK1 ◇ sKf3)) := superpose eq11 eq38 -- forward demodulation 38,11
    have eq42 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (sK1 ◇ (sKf2 ◇ (sK1 ◇ sKf3)))) ◇ ((sKf3 ◇ sK1) ◇ sK1)) := superpose eq39 eq6 -- superposition 6,39
    have eq45 (X1 : G) : (X1 ◇ X1) = sKf2 := superpose eq6 eq42 -- forward demodulation 42,6
    have eq50 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ sKf2))) ◇ (sKf2 ◇ X1)) = X2 := superpose eq45 eq6 -- superposition 6,45
    have eq56 (X1 X2 : G) : ((sKf2 ◇ (X1 ◇ (X2 ◇ sKf2))) ◇ (sKf2 ◇ X1)) = X2 := superpose eq45 eq50 -- forward demodulation 50,45
    have eq66 (X0 : G) : ((sKf2 ◇ sKf2) ◇ (sKf2 ◇ (X0 ◇ sKf2))) = X0 := superpose eq45 eq56 -- superposition 56,45
    have eq77 (X0 : G) : (sKf2 ◇ (sKf2 ◇ (X0 ◇ sKf2))) = X0 := superpose eq45 eq66 -- forward demodulation 66,45
    have eq80 (X0 : G) : (X0 ◇ (sKf2 ◇ sKf2)) = X0 := superpose eq77 eq56 -- superposition 56,77
    have eq90 (X0 : G) : (X0 ◇ sKf2) = X0 := superpose eq45 eq80 -- forward demodulation 80,45
    have eq111 : sK0 = sKf3 := superpose eq90 eq11 -- superposition 11,90
    subsumption eq111 eq12
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X2 ◇ X3)))) ◇ ((X3 ◇ X2) ◇ X2)) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := mod_symm (h11 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq14 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2)) = X0 := superpose eq8 eq7 -- superposition 7,8
  have eq16 (X0 X1 X2 : G) : (X0 ◇ X2) = (((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X0) ◇ X0)) := superpose eq8 eq7 -- superposition 7,8
  have eq19 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ (X3 ◇ ((X1 ◇ X1) ◇ X0)))) ◇ (X0 ◇ (X1 ◇ X1))) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq20 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ (X3 ◇ ((X1 ◇ X1) ◇ X0)))) ◇ X0) = X3 := superpose eq8 eq19 -- forward demodulation 19,8
  have eq23 (X0 X1 X2 : G) : (X2 ◇ X2) = (((X1 ◇ X1) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq8 eq14 -- superposition 14,8
  have eq29 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X2 := superpose eq8 eq14 -- superposition 14,8
  have eq32 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X2 ◇ X0)) = (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ ((X2 ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) := superpose eq14 eq7 -- superposition 7,14
  have eq35 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X2 ◇ X0)) = (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ (X2 ◇ (X2 ◇ X2))) := superpose eq8 eq32 -- forward demodulation 32,8
  have eq36 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) = X2 := superpose eq8 eq29 -- forward demodulation 29,8
  have eq39 (X0 X2 : G) : (X0 ◇ X0) = (X2 ◇ X2) := superpose eq16 eq23 -- forward demodulation 23,16
  have eq40 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X2 ◇ X0)) = (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X2) := superpose eq8 eq35 -- forward demodulation 35,8
  have eq41 (X0 X2 X3 : G) : (X0 ◇ X2) = ((X3 ◇ X3) ◇ (X2 ◇ X0)) := superpose eq36 eq40 -- forward demodulation 40,36
  have eq60 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq39 eq9 -- superposition 9,39
  have eq99 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1))) := superpose eq8 eq16 -- superposition 16,8
  have eq119 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ X0) := superpose eq8 eq99 -- forward demodulation 99,8
  have eq133 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ X2) ◇ X0) := superpose eq8 eq119 -- forward demodulation 119,8
  have eq277 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X1)))) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) = X3 := superpose eq16 eq20 -- superposition 20,16
  have eq297 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X0 ◇ ((X4 ◇ X4) ◇ (X2 ◇ X5))))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X5 ◇ X2) ◇ X2)) := superpose eq20 eq7 -- superposition 7,20
  have eq308 (X0 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X0 ◇ ((X4 ◇ X4) ◇ (X2 ◇ X5))))) = ((X0 ◇ X2) ◇ ((X5 ◇ X2) ◇ X2)) := superpose eq41 eq297 -- forward demodulation 297,41
  have eq328 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X1)))) ◇ (X1 ◇ (X0 ◇ X0))) = X3 := superpose eq8 eq277 -- forward demodulation 277,8
  have eq334 (X0 X2 X4 X5 : G) : (X0 ◇ ((X4 ◇ X4) ◇ (X2 ◇ X5))) = ((X0 ◇ X2) ◇ ((X5 ◇ X2) ◇ X2)) := superpose eq36 eq308 -- forward demodulation 308,36
  have eq343 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X3 ◇ ((X0 ◇ X0) ◇ X1)))) ◇ X1) = X3 := superpose eq8 eq328 -- forward demodulation 328,8
  have eq344 (X0 X2 X5 : G) : ((X0 ◇ X2) ◇ ((X5 ◇ X2) ◇ X2)) = (X0 ◇ (X5 ◇ X2)) := superpose eq41 eq334 -- forward demodulation 334,41
  have eq346 (X0 X1 X3 : G) : ((X3 ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1) = X3 := superpose eq36 eq343 -- forward demodulation 343,36
  have eq2956 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq133 eq60 -- superposition 60,133
  have eq4981 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq20 eq344 -- superposition 344,20
  have eq5283 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X3))) = ((X1 ◇ X3) ◇ X0) := superpose eq346 eq4981 -- superposition 4981,346
  have eq5315 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq4981 eq2956 -- superposition 2956,4981
  have eq6423 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ ((X2 ◇ X2) ◇ sK1))) := superpose eq133 eq5315 -- superposition 5315,133
  have eq6452 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0)) := superpose eq5283 eq6423 -- forward demodulation 6423,5283
  have eq6456 (X0 X1 : G) : sK0 ≠ (sK0 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq41 eq6452 -- forward demodulation 6452,41
  have eq6460 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq8 eq6456 -- forward demodulation 6456,8
  subsumption eq6460 eq8

set_option maxHeartbeats 1500000 in
theorem Equation110520844_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation110520844 G) : Equation42323216 G := by
  have h11 : Equation11 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    let sKf2 : G := (sK1 ◇ sK1)
    let sKf3 : G := (sK0 ◇ sKf2)
    have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X2)))) ◇ ((X2 ◇ X3) ◇ X2)) = X0 := mod_symm (h ..)
    have eq7 : sK0 ≠ (sK0 ◇ (sK1 ◇ sK1)) := mod_symm nh
    have eq8 : sKf2 = (sK1 ◇ sK1) := rfl -- local definition 8
    have eq9 : (sK1 ◇ sK1) = sKf2 := mod_symm (eq8 ..) -- reorient equations 8
    have eq10 : sKf3 = (sK0 ◇ sKf2) := rfl -- local definition 10
    have eq11 : (sK0 ◇ sKf2) = sKf3 := mod_symm (eq10 ..) -- reorient equations 10
    have eq12 : sK0 ≠ sKf3 := mod_symm eq7 -- definition folding 7,11,9
    have eq18 (X0 X1 : G) : (((X0 ◇ X0) ◇ (sK1 ◇ (X1 ◇ sKf2))) ◇ (sKf2 ◇ sK1)) = X1 := superpose eq9 eq6 -- superposition 6,9
    have eq21 (X0 : G) : ((sKf2 ◇ (sK1 ◇ (X0 ◇ sKf2))) ◇ (sKf2 ◇ sK1)) = X0 := superpose eq9 eq18 -- superposition 18,9
    have eq22 (X0 : G) : sK0 = (((X0 ◇ X0) ◇ (sK1 ◇ sKf3)) ◇ (sKf2 ◇ sK1)) := superpose eq11 eq18 -- superposition 18,11
    have eq27 (X0 X1 : G) : (sKf2 ◇ (sK1 ◇ (X0 ◇ sKf2))) = (((X1 ◇ X1) ◇ (sK1 ◇ X0)) ◇ ((sK1 ◇ sKf2) ◇ sK1)) := superpose eq21 eq6 -- superposition 6,21
    have eq35 (X0 X1 : G) : (((X0 ◇ X0) ◇ (sK1 ◇ sK0)) ◇ ((sK1 ◇ sKf2) ◇ sK1)) = ((X1 ◇ X1) ◇ (sK1 ◇ sKf3)) := superpose eq22 eq6 -- superposition 6,22
    have eq38 (X1 : G) : (sKf2 ◇ (sK1 ◇ (sK0 ◇ sKf2))) = ((X1 ◇ X1) ◇ (sK1 ◇ sKf3)) := superpose eq27 eq35 -- forward demodulation 35,27
    have eq39 (X1 : G) : (sKf2 ◇ (sK1 ◇ sKf3)) = ((X1 ◇ X1) ◇ (sK1 ◇ sKf3)) := superpose eq11 eq38 -- forward demodulation 38,11
    have eq42 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (sKf3 ◇ (sKf2 ◇ (sK1 ◇ sKf3)))) ◇ ((sKf3 ◇ sK1) ◇ sKf3)) := superpose eq39 eq6 -- superposition 6,39
    have eq45 (X1 : G) : (X1 ◇ X1) = sKf2 := superpose eq6 eq42 -- forward demodulation 42,6
    have eq50 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ sKf2))) ◇ (sKf2 ◇ X1)) = X2 := superpose eq45 eq6 -- superposition 6,45
    have eq56 (X1 X2 : G) : ((sKf2 ◇ (X1 ◇ (X2 ◇ sKf2))) ◇ (sKf2 ◇ X1)) = X2 := superpose eq45 eq50 -- forward demodulation 50,45
    have eq66 (X0 : G) : ((sKf2 ◇ sKf2) ◇ (sKf2 ◇ (X0 ◇ sKf2))) = X0 := superpose eq45 eq56 -- superposition 56,45
    have eq77 (X0 : G) : (sKf2 ◇ (sKf2 ◇ (X0 ◇ sKf2))) = X0 := superpose eq45 eq66 -- forward demodulation 66,45
    have eq80 (X0 : G) : (X0 ◇ (sKf2 ◇ sKf2)) = X0 := superpose eq77 eq56 -- superposition 56,77
    have eq90 (X0 : G) : (X0 ◇ sKf2) = X0 := superpose eq45 eq80 -- forward demodulation 80,45
    have eq108 : sK0 = sKf3 := superpose eq90 eq11 -- superposition 11,90
    subsumption eq108 eq12
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X2)))) ◇ ((X2 ◇ X3) ◇ X2)) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := mod_symm (h11 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq13 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X2) ◇ (X4 ◇ X0))) ◇ ((((X2 ◇ X3) ◇ X2) ◇ ((X5 ◇ X5) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X2))))) ◇ ((X2 ◇ X3) ◇ X2))) = X4 := superpose eq7 eq7 -- superposition 7,7
  have eq14 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2)) = X0 := superpose eq8 eq7 -- superposition 7,8
  have eq15 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ (X2 ◇ (X0 ◇ (X4 ◇ X2)))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ (X2 ◇ X4)) ◇ X2)) := superpose eq7 eq7 -- superposition 7,7
  have eq16 (X0 X1 X2 : G) : (X2 ◇ X0) = (((X1 ◇ X1) ◇ X0) ◇ ((X0 ◇ X2) ◇ X0)) := superpose eq8 eq7 -- superposition 7,8
  have eq17 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X0 ◇ (X2 ◇ ((X3 ◇ X3) ◇ X0)))) ◇ (X0 ◇ X0)) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq19 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X3 ◇ (X1 ◇ (X0 ◇ X0))))) ◇ ((X0 ◇ X0) ◇ X1)) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq20 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X3 ◇ X1))) ◇ ((X0 ◇ X0) ◇ X1)) = X3 := superpose eq8 eq19 -- forward demodulation 19,8
  have eq21 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X0 ◇ (X2 ◇ ((X3 ◇ X3) ◇ X0)))) = X2 := superpose eq8 eq17 -- forward demodulation 17,8
  have eq24 (X0 X1 X2 : G) : (X2 ◇ X2) = (((X1 ◇ X1) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq8 eq14 -- superposition 14,8
  have eq30 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X2 := superpose eq8 eq14 -- superposition 14,8
  have eq37 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) = X2 := superpose eq8 eq30 -- forward demodulation 30,8
  have eq40 (X0 X2 : G) : (X0 ◇ X0) = (X2 ◇ X2) := superpose eq16 eq24 -- forward demodulation 24,16
  have eq60 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq40 eq9 -- superposition 9,40
  have eq87 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (((X2 ◇ X2) ◇ X0) ◇ (X0 ◇ X0)) := superpose eq8 eq16 -- superposition 16,8
  have eq113 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ X2) ◇ X0) := superpose eq8 eq87 -- forward demodulation 87,8
  have eq160 (X0 X1 X2 X3 X4 : G) : (X3 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X3))) = (((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2))) := superpose eq21 eq14 -- superposition 14,21
  have eq165 (X0 X1 X2 X3 X4 : G) : (X3 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X3))) = (((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) := superpose eq8 eq160 -- forward demodulation 160,8
  have eq183 (X0 X1 X3 X4 : G) : ((X1 ◇ X1) ◇ X0) = (X3 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X3))) := superpose eq8 eq165 -- forward demodulation 165,8
  have eq244 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ (X5 ◇ X4)))) = (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) ◇ ((X2 ◇ X2) ◇ ((X4 ◇ X5) ◇ X4))) := superpose eq7 eq20 -- superposition 20,7
  have eq285 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X3 ◇ (((X2 ◇ X2) ◇ (X0 ◇ (X2 ◇ X2))) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))))) ◇ X0) = X3 := superpose eq20 eq7 -- superposition 7,20
  have eq286 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X0 ◇ X2))) := superpose eq20 eq21 -- superposition 21,20
  have eq299 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ X2) := superpose eq37 eq286 -- forward demodulation 286,37
  have eq300 (X0 X2 X3 : G) : ((X3 ◇ (((X2 ◇ X2) ◇ (X0 ◇ (X2 ◇ X2))) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2)))) ◇ X0) = X3 := superpose eq37 eq285 -- forward demodulation 285,37
  have eq328 (X0 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ (X5 ◇ X4)))) = (X0 ◇ ((X2 ◇ X2) ◇ ((X4 ◇ X5) ◇ X4))) := superpose eq37 eq244 -- forward demodulation 244,37
  have eq331 (X0 X2 X3 : G) : ((X3 ◇ ((X2 ◇ X2) ◇ (X0 ◇ (X2 ◇ X2)))) ◇ X0) = X3 := superpose eq8 eq300 -- forward demodulation 300,8
  have eq343 (X0 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ (X5 ◇ X4)))) = (X0 ◇ (X4 ◇ (X4 ◇ X5))) := superpose eq299 eq328 -- forward demodulation 328,299
  have eq346 (X0 X2 X3 : G) : ((X3 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X3 := superpose eq299 eq331 -- forward demodulation 331,299
  have eq356 (X0 X4 X5 : G) : (X0 ◇ (X4 ◇ (X4 ◇ X5))) = ((X0 ◇ (X5 ◇ X4)) ◇ X4) := superpose eq299 eq343 -- forward demodulation 343,299
  have eq570 (X0 X1 X2 X3 : G) : ((X1 ◇ (X1 ◇ X2)) ◇ X1) = ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X1 ◇ (X2 ◇ X1))))) := superpose eq15 eq37 -- superposition 37,15
  have eq589 (X0 X1 X2 : G) : ((X1 ◇ (X1 ◇ X2)) ◇ X1) = ((X1 ◇ (X1 ◇ (X2 ◇ X1))) ◇ (X0 ◇ X0)) := superpose eq299 eq570 -- forward demodulation 570,299
  have eq696 (X1 X2 : G) : (X1 ◇ (X1 ◇ (X2 ◇ X1))) = ((X1 ◇ (X1 ◇ X2)) ◇ X1) := superpose eq8 eq589 -- forward demodulation 589,8
  have eq1145 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ (X5 ◇ X3)))) = ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X3 ◇ X4)) ◇ ((X3 ◇ (X3 ◇ X5)) ◇ X3)) := superpose eq113 eq15 -- superposition 15,113
  have eq1204 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ (X5 ◇ X3)))) = ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X3 ◇ X4)) ◇ (X3 ◇ (X3 ◇ (X5 ◇ X3)))) := superpose eq696 eq1145 -- forward demodulation 1145,696
  have eq1282 (X0 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ (X5 ◇ X3)))) = (((X0 ◇ X0) ◇ (X3 ◇ X4)) ◇ (X3 ◇ (X3 ◇ (X5 ◇ X3)))) := superpose eq8 eq1204 -- forward demodulation 1204,8
  have eq1318 (X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (X3 ◇ (X4 ◇ (X5 ◇ X3)))) = ((X4 ◇ X3) ◇ (X3 ◇ (X3 ◇ (X5 ◇ X3)))) := superpose eq299 eq1282 -- forward demodulation 1282,299
  have eq1340 (X3 X4 X5 : G) : ((X4 ◇ X3) ◇ (X3 ◇ (X3 ◇ (X5 ◇ X3)))) = ((X4 ◇ (X5 ◇ X3)) ◇ X3) := superpose eq299 eq1318 -- forward demodulation 1318,299
  have eq1355 (X3 X4 X5 : G) : ((X4 ◇ X3) ◇ (X3 ◇ (X3 ◇ (X5 ◇ X3)))) = (X4 ◇ (X3 ◇ (X3 ◇ X5))) := superpose eq356 eq1340 -- forward demodulation 1340,356
  have eq1454 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X3 ◇ X4))) ◇ (((X0 ◇ X0) ◇ ((X5 ◇ X5) ◇ (X0 ◇ (X4 ◇ ((X2 ◇ X2) ◇ X0))))) ◇ (X0 ◇ X0))) = X3 := superpose eq8 eq13 -- superposition 13,8
  have eq1484 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X0 ◇ X1)) = ((((X0 ◇ X1) ◇ X0) ◇ ((X3 ◇ X3) ◇ (X0 ◇ (X0 ◇ (X1 ◇ X0))))) ◇ ((X0 ◇ X1) ◇ X0)) := superpose eq13 eq37 -- superposition 37,13
  have eq1485 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ (((((X0 ◇ X1) ◇ X0) ◇ ((X0 ◇ X1) ◇ X0)) ◇ (((X0 ◇ X1) ◇ X0) ◇ ((X0 ◇ X1) ◇ X0))) ◇ (X3 ◇ ((((X0 ◇ X1) ◇ X0) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (X0 ◇ (X1 ◇ X0))))) ◇ ((X0 ◇ X1) ◇ X0))))) ◇ (X0 ◇ X1)) = X3 := superpose eq13 eq20 -- superposition 20,13
  have eq1510 (X0 X1 X3 X4 : G) : (((X3 ◇ ((((X0 ◇ X1) ◇ X0) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (X0 ◇ (X1 ◇ X0))))) ◇ ((X0 ◇ X1) ◇ X0))) ◇ ((((X0 ◇ X1) ◇ X0) ◇ ((X0 ◇ X1) ◇ X0)) ◇ (((X0 ◇ X1) ◇ X0) ◇ ((X0 ◇ X1) ◇ X0)))) ◇ (X0 ◇ X1)) = X3 := superpose eq299 eq1485 -- forward demodulation 1485,299
  have eq1511 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ (X0 ◇ X1)) = ((((X0 ◇ X1) ◇ X0) ◇ ((X0 ◇ (X1 ◇ X0)) ◇ X0)) ◇ ((X0 ◇ X1) ◇ X0)) := superpose eq299 eq1484 -- forward demodulation 1484,299
  have eq1541 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X3 ◇ X4))) ◇ ((X0 ◇ X0) ◇ ((X5 ◇ X5) ◇ (X0 ◇ (X4 ◇ ((X2 ◇ X2) ◇ X0)))))) = X3 := superpose eq8 eq1454 -- forward demodulation 1454,8
  have eq1625 (X0 X1 X3 X4 : G) : ((X3 ◇ ((((X0 ◇ X1) ◇ X0) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (X0 ◇ (X1 ◇ X0))))) ◇ ((X0 ◇ X1) ◇ X0))) ◇ (X0 ◇ X1)) = X3 := superpose eq8 eq1510 -- forward demodulation 1510,8
  have eq1626 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ (X0 ◇ X1)) = ((((X0 ◇ X1) ◇ X0) ◇ (X0 ◇ (X0 ◇ (X0 ◇ X1)))) ◇ ((X0 ◇ X1) ◇ X0)) := superpose eq356 eq1511 -- forward demodulation 1511,356
  have eq1655 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X3 ◇ X4))) ◇ ((X0 ◇ (X4 ◇ ((X2 ◇ X2) ◇ X0))) ◇ (X5 ◇ X5))) = X3 := superpose eq299 eq1541 -- forward demodulation 1541,299
  have eq1731 (X0 X1 X3 : G) : ((X3 ◇ ((((X0 ◇ X1) ◇ X0) ◇ ((X0 ◇ (X1 ◇ X0)) ◇ X0)) ◇ ((X0 ◇ X1) ◇ X0))) ◇ (X0 ◇ X1)) = X3 := superpose eq299 eq1625 -- forward demodulation 1625,299
  have eq1732 (X0 X1 : G) : (X1 ◇ X0) = ((((X0 ◇ X1) ◇ X0) ◇ (X0 ◇ (X0 ◇ (X0 ◇ X1)))) ◇ ((X0 ◇ X1) ◇ X0)) := superpose eq299 eq1626 -- forward demodulation 1626,299
  have eq1761 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X3 ◇ X4))) ◇ (X0 ◇ (X4 ◇ ((X2 ◇ X2) ◇ X0)))) = X3 := superpose eq8 eq1655 -- forward demodulation 1655,8
  have eq1833 (X0 X1 X3 : G) : ((X3 ◇ ((((X0 ◇ X1) ◇ X0) ◇ (X0 ◇ (X0 ◇ (X0 ◇ X1)))) ◇ ((X0 ◇ X1) ◇ X0))) ◇ (X0 ◇ X1)) = X3 := superpose eq356 eq1731 -- forward demodulation 1731,356
  have eq1853 (X0 X2 X3 X4 : G) : (((X3 ◇ X4) ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X4 ◇ ((X2 ◇ X2) ◇ X0)))) = X3 := superpose eq299 eq1761 -- forward demodulation 1761,299
  have eq1906 (X0 X1 X3 : G) : ((X3 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X3 := superpose eq1732 eq1833 -- forward demodulation 1833,1732
  have eq1920 (X0 X2 X3 X4 : G) : ((X3 ◇ X4) ◇ (X0 ◇ (X4 ◇ ((X2 ◇ X2) ◇ X0)))) = X3 := superpose eq8 eq1853 -- forward demodulation 1853,8
  have eq3298 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X5 ◇ X5) ◇ (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X2))))) ◇ ((X2 ◇ (X2 ◇ X4)) ◇ X2)) := superpose eq346 eq15 -- superposition 15,346
  have eq3332 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X5 ◇ X5) ◇ (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X2))))) ◇ (X2 ◇ (X2 ◇ (X4 ◇ X2)))) := superpose eq696 eq3298 -- forward demodulation 3298,696
  have eq3378 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (((X0 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X2))) ◇ X2) ◇ (X2 ◇ (X2 ◇ (X4 ◇ X2)))) := superpose eq299 eq3332 -- forward demodulation 3332,299
  have eq3409 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X2))) ◇ (X2 ◇ (X2 ◇ X4))) := superpose eq1355 eq3378 -- forward demodulation 3378,1355
  have eq3431 (X0 X1 X2 X4 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ (X2 ◇ X4)) ◇ (X2 ◇ (X2 ◇ X4))) := superpose eq299 eq3409 -- forward demodulation 3409,299
  have eq3445 (X0 X2 X4 : G) : (X0 ◇ X2) = ((X0 ◇ (X2 ◇ X4)) ◇ (X2 ◇ (X2 ◇ X4))) := superpose eq299 eq3431 -- forward demodulation 3431,299
  have eq6724 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ ((X0 ◇ (sK1 ◇ ((X1 ◇ X1) ◇ X0))) ◇ sK2))) := superpose eq183 eq60 -- superposition 60,183
  have eq6733 (X0 X1 X2 X3 : G) : (X2 ◇ X1) = (X0 ◇ ((X1 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq183 eq1906 -- superposition 1906,183
  have eq8701 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X0) ◇ (sK1 ◇ (X0 ◇ X1))) ◇ sK2))) := superpose eq299 eq6724 -- superposition 6724,299
  have eq9707 (X0 X1 X2 X3 : G) : ((X1 ◇ X0) ◇ X2) = (X1 ◇ (X2 ◇ (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X2))))) := superpose eq346 eq356 -- superposition 356,346
  have eq11558 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X2) ◇ (X3 ◇ ((X2 ◇ ((X4 ◇ X4) ◇ (X0 ◇ X2))) ◇ (X0 ◇ X2))))) = (((X5 ◇ X5) ◇ ((X0 ◇ X2) ◇ X3)) ◇ (X0 ◇ (X0 ◇ X2))) := superpose eq1920 eq15 -- superposition 15,1920
  have eq11644 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X2) ◇ (X3 ◇ ((X2 ◇ ((X4 ◇ X4) ◇ (X0 ◇ X2))) ◇ (X0 ◇ X2))))) = ((X3 ◇ (X0 ◇ X2)) ◇ (X0 ◇ (X0 ◇ X2))) := superpose eq299 eq11558 -- forward demodulation 11558,299
  have eq11784 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X0) = ((X1 ◇ X1) ◇ ((X0 ◇ X2) ◇ (X3 ◇ ((X2 ◇ ((X4 ◇ X4) ◇ (X0 ◇ X2))) ◇ (X0 ◇ X2))))) := superpose eq3445 eq11644 -- forward demodulation 11644,3445
  have eq11871 (X0 X2 X3 X4 : G) : (X3 ◇ X0) = ((X3 ◇ ((X2 ◇ ((X4 ◇ X4) ◇ (X0 ◇ X2))) ◇ (X0 ◇ X2))) ◇ (X0 ◇ X2)) := superpose eq299 eq11784 -- forward demodulation 11784,299
  have eq11908 (X0 X2 X3 X4 : G) : (X3 ◇ X0) = (X3 ◇ ((X0 ◇ X2) ◇ ((X0 ◇ X2) ◇ (X2 ◇ ((X4 ◇ X4) ◇ (X0 ◇ X2)))))) := superpose eq356 eq11871 -- forward demodulation 11871,356
  have eq11929 (X0 X2 X3 : G) : (X3 ◇ X0) = ((X3 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq9707 eq11908 -- forward demodulation 11908,9707
  have eq12064 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ (sK1 ◇ (X1 ◇ X1))) ◇ sK2))) := superpose eq113 eq8701 -- superposition 8701,113
  have eq12066 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ ((X0 ◇ X0) ◇ (sK1 ◇ (X1 ◇ X1))))) := superpose eq11929 eq12064 -- forward demodulation 12064,11929
  have eq12146 (X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq299 eq12066 -- forward demodulation 12066,299
  have eq12212 (X2 : G) : sK0 ≠ (sK0 ◇ (X2 ◇ X2)) := superpose eq6733 eq12146 -- forward demodulation 12146,6733
  subsumption eq12212 eq8

set_option maxHeartbeats 1500000 in
theorem Equation122704164_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation122704164 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X2) ◇ (X0 ◇ X2))) ◇ (X3 ◇ X2)) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ (((X3 ◇ X2) ◇ X3) ◇ (X0 ◇ X3))) = (((X1 ◇ X1) ◇ ((((X2 ◇ X3) ◇ X4) ◇ (X2 ◇ X3)) ◇ X0)) ◇ (X4 ◇ (X2 ◇ X3))) := superpose eq6 eq6 -- superposition 6,6
    have eq11 (X0 X1 X2 : G) : (((X0 ◇ X1) ◇ ((X1 ◇ X2) ◇ X1)) ◇ (X2 ◇ X1)) = X0 := superpose eq6 eq6 -- superposition 6,6
    have eq13 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X2) ◇ (X0 ◇ X2))) = ((X0 ◇ (((X3 ◇ X2) ◇ X4) ◇ (X3 ◇ X2))) ◇ (X4 ◇ (X3 ◇ X2))) := superpose eq6 eq11 -- superposition 11,6
    have eq14 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ ((X1 ◇ X2) ◇ X1)) = ((X0 ◇ (((X2 ◇ X1) ◇ X3) ◇ (X2 ◇ X1))) ◇ (X3 ◇ (X2 ◇ X1))) := superpose eq11 eq11 -- superposition 11,11
    have eq26 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X2) ◇ (X0 ◇ X2))) = ((X0 ◇ X2) ◇ ((X2 ◇ X3) ◇ X2)) := superpose eq14 eq13 -- forward demodulation 13,14
    have eq176 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ X1) ◇ ((X3 ◇ (X2 ◇ X1)) ◇ X1))) = X3 := superpose eq10 eq6 -- superposition 6,10
    have eq211 (X1 X2 X3 : G) : (((X3 ◇ (X2 ◇ X1)) ◇ X1) ◇ ((X1 ◇ X2) ◇ X1)) = X3 := superpose eq26 eq176 -- forward demodulation 176,26
    have eq384 (X0 X1 X2 : G) : (X1 ◇ X1) = (X0 ◇ (((X0 ◇ X2) ◇ ((X2 ◇ X0) ◇ X2)) ◇ (X0 ◇ X2))) := superpose eq6 eq211 -- superposition 211,6
    have eq441 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq11 eq384 -- forward demodulation 384,11
    have eq796 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq441 eq7 -- superposition 7,441
    subsumption eq796 eq441
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X2) ◇ (X0 ◇ X2))) ◇ (X3 ◇ X2)) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq25 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X2) ◇ (X0 ◇ X0))) ◇ (X3 ◇ X2)) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq29 (X0 X1 X2 : G) : (((X0 ◇ X1) ◇ ((X1 ◇ X2) ◇ X1)) ◇ (X2 ◇ X1)) = X0 := superpose eq7 eq7 -- superposition 7,7
  have eq31 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X1)) := superpose eq8 eq7 -- superposition 7,8
  have eq33 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X3 ◇ X2))) ◇ (X0 ◇ X0)) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq34 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ ((((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ (((X3 ◇ X2) ◇ X3) ◇ (X0 ◇ X3)))) ◇ (X2 ◇ X3)) ◇ (X5 ◇ (X2 ◇ X3)))) ◇ X0) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq38 (X0 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) = X2 := superpose eq31 eq25 -- forward demodulation 25,31
  have eq43 (X2 X3 : G) : ((X2 ◇ (X2 ◇ X3)) ◇ (X3 ◇ X2)) = X2 := superpose eq31 eq38 -- forward demodulation 38,31
  have eq52 (X0 X1 X2 X3 : G) : ((X1 ◇ X0) ◇ (X2 ◇ X2)) = ((X3 ◇ X3) ◇ (X0 ◇ X1)) := superpose eq31 eq31 -- superposition 31,31
  have eq68 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq31 eq52 -- forward demodulation 52,31
  have eq78 (X0 X1 : G) : ((X1 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X1 := superpose eq8 eq43 -- superposition 43,8
  have eq82 (X0 X1 X2 : G) : ((X1 ◇ X0) ◇ (X0 ◇ (X0 ◇ X1))) = ((X2 ◇ X2) ◇ X0) := superpose eq43 eq31 -- superposition 31,43
  have eq91 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq68 eq78 -- forward demodulation 78,68
  have eq122 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ X2) ◇ X0) := superpose eq91 eq31 -- superposition 31,91
  have eq284 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X4)) ◇ X0)) ◇ (X2 ◇ X2)) = ((X0 ◇ X4) ◇ ((X4 ◇ X3) ◇ X4)) := superpose eq29 eq33 -- superposition 33,29
  have eq318 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ (X2 ◇ X2)) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ (((X2 ◇ X2) ◇ X4) ◇ (X0 ◇ X4)))) ◇ (X2 ◇ X2))) ◇ X0) = X1 := superpose eq33 eq29 -- superposition 29,33
  have eq328 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ (((X2 ◇ X2) ◇ X4) ◇ (X0 ◇ X4))))) ◇ X0) = X1 := superpose eq68 eq318 -- forward demodulation 318,68
  have eq351 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X4)) ◇ X0)) = ((X0 ◇ X4) ◇ ((X4 ◇ X3) ◇ X4)) := superpose eq68 eq284 -- forward demodulation 284,68
  have eq368 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ (X2 ◇ X2)) ◇ ((((X2 ◇ X2) ◇ X4) ◇ (X0 ◇ X4)) ◇ (X3 ◇ X3))) ◇ X0) = X1 := superpose eq31 eq328 -- forward demodulation 328,31
  have eq384 (X0 X2 X3 X4 : G) : ((X0 ◇ X4) ◇ ((X4 ◇ X3) ◇ X4)) = (X0 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X4))) := superpose eq31 eq351 -- forward demodulation 351,31
  have eq399 (X0 X1 X2 X4 : G) : (((X1 ◇ (X2 ◇ X2)) ◇ (((X2 ◇ X2) ◇ X4) ◇ (X0 ◇ X4))) ◇ X0) = X1 := superpose eq68 eq368 -- forward demodulation 368,68
  have eq408 (X0 X3 X4 : G) : ((X0 ◇ X4) ◇ ((X4 ◇ X3) ◇ X4)) = (X0 ◇ (X4 ◇ X3)) := superpose eq31 eq384 -- forward demodulation 384,31
  have eq417 (X0 X1 X2 X4 : G) : ((X1 ◇ (((X2 ◇ X2) ◇ X4) ◇ (X0 ◇ X4))) ◇ X0) = X1 := superpose eq91 eq399 -- forward demodulation 399,91
  have eq513 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq122 eq15 -- superposition 15,122
  have eq1493 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X3) = ((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X0) ◇ X1) ◇ ((X3 ◇ X4) ◇ X1)))) := superpose eq34 eq31 -- superposition 31,34
  have eq1496 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X1 ◇ X0) ◇ X1) ◇ (sK1 ◇ X1)))) ◇ sK2))) := superpose eq34 eq513 -- superposition 513,34
  have eq1542 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X1) ◇ ((sK1 ◇ X1) ◇ ((X1 ◇ X0) ◇ X1))) ◇ sK2))) := superpose eq31 eq1496 -- forward demodulation 1496,31
  have eq1545 (X0 X1 X3 X4 : G) : (X4 ◇ X3) = ((X0 ◇ X1) ◇ (((X3 ◇ X4) ◇ X1) ◇ ((X1 ◇ X0) ◇ X1))) := superpose eq31 eq1493 -- forward demodulation 1493,31
  have eq1695 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X1) ◇ (sK1 ◇ (X1 ◇ X0))) ◇ sK2))) := superpose eq408 eq1542 -- forward demodulation 1542,408
  have eq1698 (X0 X1 X3 X4 : G) : (X4 ◇ X3) = ((X0 ◇ X1) ◇ ((X3 ◇ X4) ◇ (X1 ◇ X0))) := superpose eq408 eq1545 -- forward demodulation 1545,408
  have eq2161 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ ((X0 ◇ (sK1 ◇ ((X2 ◇ X2) ◇ X0))) ◇ sK2))) := superpose eq91 eq1695 -- superposition 1695,91
  have eq4542 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ (sK2 ◇ (sK1 ◇ ((X1 ◇ X1) ◇ sK2))))) := superpose eq408 eq2161 -- superposition 2161,408
  have eq4805 (X0 X2 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ sK0) ◇ (sK0 ◇ (sK0 ◇ X0))) ◇ (sK2 ◇ (sK1 ◇ ((X2 ◇ X2) ◇ sK2))))) := superpose eq82 eq4542 -- superposition 4542,82
  have eq5743 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ X2) = (X0 ◇ ((X2 ◇ X1) ◇ (X5 ◇ (X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ X4)))))) := superpose eq417 eq1698 -- superposition 1698,417
  have eq6148 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ sK0) ◇ (sK0 ◇ (sK0 ◇ X2))) ◇ (sK2 ◇ (sK1 ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK2 ◇ X1)))))) := superpose eq417 eq4805 -- superposition 4805,417
  have eq6151 (X2 : G) : sK0 ≠ ((sK0 ◇ (sK0 ◇ X2)) ◇ (X2 ◇ sK0)) := superpose eq5743 eq6148 -- forward demodulation 6148,5743
  subsumption eq6151 eq43

set_option maxHeartbeats 1500000 in
theorem Equation122704989_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation122704989 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  let sKf3 : G := (sK1 ◇ sK1)
  let sKf4 : G := (sKf3 ◇ sK0)
  let sKf5 : G := (sKf4 ◇ sK2)
  let sKf6 : G := (sKf3 ◇ sK1)
  let sKf7 : G := (sKf6 ◇ sK2)
  let sKf8 : G := (sKf5 ◇ sKf7)
  let sKf9 : G := (sK1 ◇ sKf8)
  have eq6 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq7 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X3) ◇ (X0 ◇ X3))) ◇ (X3 ◇ X2)) = X0 := mod_symm (h ..)
  have eq8 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 8
  have eq9 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq8 ..) -- reorient equations 8
  have eq10 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 10
  have eq11 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 12
  have eq13 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 14
  have eq15 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 16
  have eq17 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 18
  have eq19 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 20
  have eq21 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sK0 ≠ sKf9 := mod_symm eq6 -- definition folding 6,21,19,17,15,9,13,11,9
  have eq25 (X0 X1 X2 : G) : (((X0 ◇ X1) ◇ ((X2 ◇ X1) ◇ X1)) ◇ (X1 ◇ X2)) = X0 := superpose eq7 eq7 -- superposition 7,7
  have eq27 (X0 X1 X2 : G) : ((sKf3 ◇ (((X0 ◇ X1) ◇ X1) ◇ (X2 ◇ X1))) ◇ (X1 ◇ X0)) = X2 := superpose eq9 eq7 -- superposition 7,9
  have eq30 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((sKf3 ◇ sK1) ◇ (X1 ◇ sK1))) ◇ sKf3) = X1 := superpose eq9 eq7 -- superposition 7,9
  have eq31 (X0 X1 : G) : (((X0 ◇ X0) ◇ (sKf6 ◇ (X1 ◇ sK1))) ◇ sKf3) = X1 := superpose eq15 eq30 -- forward demodulation 30,15
  have eq33 (X0 : G) : ((sKf3 ◇ (sKf6 ◇ (X0 ◇ sK1))) ◇ sKf3) = X0 := superpose eq9 eq31 -- superposition 31,9
  have eq34 (X0 : G) : sK1 = (((X0 ◇ X0) ◇ (sKf6 ◇ sKf3)) ◇ sKf3) := superpose eq9 eq31 -- superposition 31,9
  have eq35 (X0 : G) : (((X0 ◇ sK1) ◇ sKf6) ◇ sKf3) = X0 := superpose eq7 eq31 -- superposition 31,7
  have eq42 : sK1 = ((sKf3 ◇ sKf6) ◇ sKf3) := superpose eq9 eq35 -- superposition 35,9
  have eq44 (X0 X1 X2 : G) : ((X0 ◇ sK1) ◇ sKf6) = (((X1 ◇ X1) ◇ (((X2 ◇ sKf3) ◇ sKf3) ◇ X0)) ◇ (sKf3 ◇ X2)) := superpose eq35 eq7 -- superposition 7,35
  have eq65 : sK1 = ((sKf3 ◇ (sKf6 ◇ sKf3)) ◇ sKf3) := superpose eq9 eq33 -- superposition 33,9
  have eq66 : sKf3 = ((sKf3 ◇ (sKf6 ◇ sKf6)) ◇ sKf3) := superpose eq15 eq33 -- superposition 33,15
  have eq75 (X0 X1 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ sKf3) ◇ sKf3) ◇ sK1)) ◇ (sKf3 ◇ X1)) = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq65 eq7 -- superposition 7,65
  have eq77 : ((sK1 ◇ sK1) ◇ sKf6) = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq44 eq75 -- forward demodulation 75,44
  have eq78 : (sKf3 ◇ sKf6) = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq9 eq77 -- forward demodulation 77,9
  have eq83 (X0 X1 : G) : (sKf3 ◇ (sKf6 ◇ sKf6)) = (((X0 ◇ X0) ◇ (((X1 ◇ sKf3) ◇ sKf3) ◇ sKf3)) ◇ (sKf3 ◇ X1)) := superpose eq66 eq7 -- superposition 7,66
  have eq85 : ((sKf3 ◇ sK1) ◇ sKf6) = (sKf3 ◇ (sKf6 ◇ sKf6)) := superpose eq44 eq83 -- forward demodulation 83,44
  have eq86 : (sKf6 ◇ sKf6) = (sKf3 ◇ (sKf6 ◇ sKf6)) := superpose eq15 eq85 -- forward demodulation 85,15
  have eq89 (X0 X1 : G) : sKf3 = (((X0 ◇ X0) ◇ (((X1 ◇ (sKf6 ◇ sKf3)) ◇ (sKf6 ◇ sKf3)) ◇ (sKf3 ◇ sKf6))) ◇ ((sKf6 ◇ sKf3) ◇ X1)) := superpose eq78 eq7 -- superposition 7,78
  have eq100 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ sKf3) ◇ sKf3) ◇ sK1)) ◇ (sKf3 ◇ X1)) = ((X2 ◇ X2) ◇ (sKf6 ◇ sKf3)) := superpose eq34 eq7 -- superposition 7,34
  have eq102 (X2 : G) : ((sK1 ◇ sK1) ◇ sKf6) = ((X2 ◇ X2) ◇ (sKf6 ◇ sKf3)) := superpose eq44 eq100 -- forward demodulation 100,44
  have eq103 (X2 : G) : (sKf3 ◇ sKf6) = ((X2 ◇ X2) ◇ (sKf6 ◇ sKf3)) := superpose eq9 eq102 -- forward demodulation 102,9
  have eq115 (X0 X1 X2 : G) : (X2 ◇ X2) = (((X0 ◇ X0) ◇ (((X1 ◇ (sKf6 ◇ sKf3)) ◇ (sKf6 ◇ sKf3)) ◇ (sKf3 ◇ sKf6))) ◇ ((sKf6 ◇ sKf3) ◇ X1)) := superpose eq103 eq7 -- superposition 7,103
  have eq117 (X2 : G) : sKf3 = (X2 ◇ X2) := superpose eq89 eq115 -- forward demodulation 115,89
  have eq129 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ X0)) := superpose eq117 eq7 -- superposition 7,117
  have eq155 : (sKf3 ◇ sK1) = (sKf3 ◇ (sKf3 ◇ sKf6)) := superpose eq42 eq129 -- superposition 129,42
  have eq161 : (sKf8 ◇ sK1) = (sKf3 ◇ sKf9) := superpose eq21 eq129 -- superposition 129,21
  have eq162 : (sK0 ◇ sKf3) = (sKf3 ◇ sKf4) := superpose eq11 eq129 -- superposition 129,11
  have eq166 (X0 X1 : G) : (sKf3 ◇ (X0 ◇ X1)) = ((X1 ◇ X0) ◇ sKf3) := superpose eq129 eq129 -- superposition 129,129
  have eq169 : (sK2 ◇ sKf6) = (sKf3 ◇ sKf7) := superpose eq17 eq129 -- superposition 129,17
  have eq179 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ sKf3) := superpose eq129 eq166 -- forward demodulation 166,129
  have eq186 : (sKf3 ◇ sK1) = (sKf6 ◇ sKf3) := superpose eq129 eq155 -- forward demodulation 155,129
  have eq200 : sKf6 = (sKf6 ◇ sKf3) := superpose eq15 eq186 -- forward demodulation 186,15
  have eq215 (X0 : G) : sK1 = (((X0 ◇ X0) ◇ sKf6) ◇ sKf3) := superpose eq200 eq34 -- superposition 34,200
  have eq223 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ sKf6) := superpose eq179 eq215 -- forward demodulation 215,179
  have eq226 : sK1 = (sKf3 ◇ sKf6) := superpose eq117 eq223 -- forward demodulation 223,117
  have eq234 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((sK1 ◇ sKf6) ◇ (X1 ◇ sKf6))) ◇ (sKf6 ◇ sKf3)) = X1 := superpose eq226 eq7 -- superposition 7,226
  have eq235 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((sK1 ◇ sKf6) ◇ (X1 ◇ sKf6))) ◇ sKf6) = X1 := superpose eq200 eq234 -- forward demodulation 234,200
  have eq239 (X1 : G) : ((sKf3 ◇ ((sK1 ◇ sKf6) ◇ (X1 ◇ sKf6))) ◇ sKf6) = X1 := superpose eq117 eq235 -- forward demodulation 235,117
  have eq242 (X1 : G) : (((X1 ◇ sKf6) ◇ (sK1 ◇ sKf6)) ◇ sKf6) = X1 := superpose eq129 eq239 -- forward demodulation 239,129
  have eq258 : sKf8 = (((sKf3 ◇ sKf9) ◇ sKf6) ◇ sKf3) := superpose eq161 eq35 -- superposition 35,161
  have eq269 : sKf8 = ((sKf3 ◇ sKf9) ◇ sKf6) := superpose eq179 eq258 -- forward demodulation 258,179
  have eq364 (X0 X1 : G) : ((X0 ◇ sK1) ◇ sKf6) = ((X0 ◇ ((X1 ◇ sKf3) ◇ sKf3)) ◇ (sKf3 ◇ X1)) := superpose eq35 eq25 -- superposition 25,35
  have eq423 (X0 : G) : (((X0 ◇ (sKf6 ◇ sKf3)) ◇ (sKf3 ◇ sKf6)) ◇ ((sKf6 ◇ sKf3) ◇ (sKf6 ◇ sKf3))) = X0 := superpose eq103 eq25 -- superposition 25,103
  have eq444 (X0 : G) : (((X0 ◇ sKf3) ◇ (((sKf6 ◇ sKf6) ◇ sKf3) ◇ sKf3)) ◇ (sKf6 ◇ sKf6)) = X0 := superpose eq86 eq25 -- superposition 25,86
  have eq479 (X0 : G) : (((X0 ◇ sKf3) ◇ ((sKf3 ◇ sKf3) ◇ sKf3)) ◇ sKf3) = X0 := superpose eq117 eq444 -- forward demodulation 444,117
  have eq497 (X0 : G) : (((X0 ◇ (sKf6 ◇ sKf3)) ◇ (sKf3 ◇ sKf6)) ◇ sKf3) = X0 := superpose eq117 eq423 -- forward demodulation 423,117
  have eq538 (X0 X1 : G) : ((X0 ◇ sK1) ◇ sKf6) = ((X0 ◇ (X1 ◇ sKf3)) ◇ (sKf3 ◇ X1)) := superpose eq179 eq364 -- forward demodulation 364,179
  have eq553 (X0 : G) : ((X0 ◇ sKf3) ◇ ((sKf3 ◇ sKf3) ◇ sKf3)) = X0 := superpose eq179 eq479 -- forward demodulation 479,179
  have eq566 (X0 : G) : ((X0 ◇ (sKf6 ◇ sKf3)) ◇ (sKf3 ◇ sKf6)) = X0 := superpose eq179 eq497 -- forward demodulation 497,179
  have eq593 (X0 : G) : ((X0 ◇ sKf3) ◇ (sKf3 ◇ sKf3)) = X0 := superpose eq179 eq553 -- forward demodulation 553,179
  have eq605 (X0 : G) : ((X0 ◇ sK1) ◇ sKf6) = X0 := superpose eq538 eq566 -- forward demodulation 566,538
  have eq619 (X0 : G) : ((X0 ◇ sKf3) ◇ sKf3) = X0 := superpose eq117 eq593 -- forward demodulation 593,117
  have eq635 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq179 eq619 -- forward demodulation 619,179
  have eq717 (X0 X1 : G) : ((sKf3 ◇ ((sKf3 ◇ X0) ◇ (X1 ◇ X0))) ◇ sKf3) = X1 := superpose eq117 eq27 -- superposition 27,117
  have eq798 (X0 X1 : G) : (sKf3 ◇ ((sKf3 ◇ X0) ◇ (X1 ◇ X0))) = X1 := superpose eq179 eq717 -- forward demodulation 717,179
  have eq904 (X0 X1 : G) : ((X1 ◇ X0) ◇ (sKf3 ◇ X0)) = X1 := superpose eq129 eq798 -- forward demodulation 798,129
  have eq1096 : sK0 = (sKf3 ◇ sKf4) := superpose eq635 eq162 -- superposition 162,635
  have eq1546 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ ((X2 ◇ X1) ◇ X1)) = (X0 ◇ (sKf3 ◇ (X1 ◇ X2))) := superpose eq25 eq904 -- superposition 904,25
  have eq1575 : sKf4 = (sKf5 ◇ (sKf3 ◇ sK2)) := superpose eq13 eq904 -- superposition 904,13
  have eq1577 : sKf5 = (sKf8 ◇ (sKf3 ◇ sKf7)) := superpose eq19 eq904 -- superposition 904,19
  have eq1587 (X0 : G) : ((X0 ◇ sK0) ◇ sKf4) = X0 := superpose eq11 eq904 -- superposition 904,11
  have eq1649 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ ((X2 ◇ X1) ◇ X1)) = (X0 ◇ (X2 ◇ X1)) := superpose eq129 eq1546 -- forward demodulation 1546,129
  have eq1745 : (sKf3 ◇ sKf4) = ((sKf3 ◇ sK2) ◇ sKf5) := superpose eq1575 eq129 -- superposition 129,1575
  have eq1748 : sK0 = ((sKf3 ◇ sK2) ◇ sKf5) := superpose eq1096 eq1745 -- forward demodulation 1745,1096
  have eq1784 : (sKf3 ◇ sKf5) = ((sKf3 ◇ sKf7) ◇ sKf8) := superpose eq1577 eq129 -- superposition 129,1577
  have eq1856 (X0 X1 : G) : (((X1 ◇ (X0 ◇ sK0)) ◇ ((sKf4 ◇ (X0 ◇ sK0)) ◇ (X0 ◇ sK0))) ◇ X0) = X1 := superpose eq1587 eq25 -- superposition 25,1587
  have eq1862 (X0 : G) : (sKf3 ◇ X0) = (sKf4 ◇ (X0 ◇ sK0)) := superpose eq1587 eq129 -- superposition 129,1587
  have eq1868 (X0 X1 : G) : ((X1 ◇ (sKf4 ◇ (X0 ◇ sK0))) ◇ X0) = X1 := superpose eq1649 eq1856 -- forward demodulation 1856,1649
  have eq1874 (X0 X1 : G) : ((X1 ◇ (sKf3 ◇ X0)) ◇ X0) = X1 := superpose eq1862 eq1868 -- forward demodulation 1868,1862
  have eq5561 (X0 : G) : (X0 ◇ sK1) = ((X0 ◇ (sK1 ◇ sKf6)) ◇ sKf6) := superpose eq605 eq242 -- superposition 242,605
  have eq5567 : (sKf3 ◇ sKf9) = ((sKf8 ◇ (sK1 ◇ sKf6)) ◇ sKf6) := superpose eq269 eq242 -- superposition 242,269
  have eq8526 (X0 : G) : (sKf3 ◇ (X0 ◇ sK1)) = (sKf6 ◇ (X0 ◇ (sK1 ◇ sKf6))) := superpose eq5561 eq129 -- superposition 129,5561
  have eq8538 (X0 : G) : (sK1 ◇ X0) = (sKf6 ◇ (X0 ◇ (sK1 ◇ sKf6))) := superpose eq129 eq8526 -- forward demodulation 8526,129
  have eq8596 (X0 : G) : (((X0 ◇ sKf6) ◇ ((sKf3 ◇ sKf9) ◇ sKf6)) ◇ (sKf6 ◇ (sKf8 ◇ (sK1 ◇ sKf6)))) = X0 := superpose eq5567 eq25 -- superposition 25,5567
  have eq8622 (X0 : G) : (((X0 ◇ sKf6) ◇ ((sKf3 ◇ sKf9) ◇ sKf6)) ◇ (sK1 ◇ sKf8)) = X0 := superpose eq8538 eq8596 -- forward demodulation 8596,8538
  have eq8642 (X0 : G) : (((X0 ◇ sKf6) ◇ ((sKf3 ◇ sKf9) ◇ sKf6)) ◇ sKf9) = X0 := superpose eq21 eq8622 -- forward demodulation 8622,21
  have eq8653 (X0 : G) : (((X0 ◇ sKf6) ◇ sKf8) ◇ sKf9) = X0 := superpose eq269 eq8642 -- forward demodulation 8642,269
  have eq8681 : sK2 = (((sKf3 ◇ sKf7) ◇ sKf8) ◇ sKf9) := superpose eq169 eq8653 -- superposition 8653,169
  have eq8718 : sK2 = ((sKf3 ◇ sKf5) ◇ sKf9) := superpose eq1784 eq8681 -- forward demodulation 8681,1784
  have eq8752 : (sKf3 ◇ sK2) = (sKf9 ◇ (sKf3 ◇ sKf5)) := superpose eq8718 eq129 -- superposition 129,8718
  have eq9360 : sKf9 = ((sKf3 ◇ sK2) ◇ sKf5) := superpose eq8752 eq1874 -- superposition 1874,8752
  have eq9398 : sK0 = sKf9 := superpose eq1748 eq9360 -- forward demodulation 9360,1748
  subsumption eq9398 eq22

end HNAllLaws

#print axioms HNAllLaws.Equation90252914_implies_Equation42323216
#print axioms HNAllLaws.Equation90271271_implies_Equation42323216
#print axioms HNAllLaws.Equation90276806_implies_Equation42323216
#print axioms HNAllLaws.Equation102401815_implies_Equation42323216
#print axioms HNAllLaws.Equation102751108_implies_Equation42323216
#print axioms HNAllLaws.Equation105881069_implies_Equation42323216
#print axioms HNAllLaws.Equation110520442_implies_Equation42323216
#print axioms HNAllLaws.Equation110520844_implies_Equation42323216
#print axioms HNAllLaws.Equation122704164_implies_Equation42323216
#print axioms HNAllLaws.Equation122704989_implies_Equation42323216
