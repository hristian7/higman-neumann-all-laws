import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

set_option maxHeartbeats 1500000 in
theorem Equation69581778_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation69581778 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)) ◇ X1))) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ X3)) ◇ (X1 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ X3))) ◇ (X4 ◇ ((X5 ◇ (X0 ◇ X4)) ◇ (X1 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ X3))))) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq9 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (X1 ◇ X1))) ◇ ((X4 ◇ X0) ◇ (X1 ◇ X1)))) = X4 := superpose eq6 eq6 -- superposition 6,6
    have eq10 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ (((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X4) ◇ X1))) ◇ X3) ◇ (X0 ◇ X1))) := superpose eq6 eq6 -- superposition 6,6
    have eq16 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq10 eq10 -- superposition 10,10
    have eq22 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = ((X0 ◇ X0) ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq10 eq6 -- superposition 6,10
    have eq23 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X2 ◇ X2))) ◇ ((X4 ◇ X4) ◇ X2))) = (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X2 ◇ X2)) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X2 ◇ X2)))) := superpose eq10 eq6 -- superposition 6,10
    have eq30 (X0 X1 X2 X3 X4 X5 X6 : G) : (X5 ◇ X5) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ (((X3 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X5) ◇ X3)) ◇ X5)) ◇ (((X6 ◇ X6) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (X1 ◇ X1))) ◇ (X0 ◇ (X1 ◇ X1)))) := superpose eq6 eq9 -- superposition 9,6
    have eq36 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ ((X3 ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X3) ◇ (X1 ◇ X1))) ◇ ((X5 ◇ X0) ◇ (X1 ◇ X1)))) = X5 := superpose eq9 eq6 -- superposition 6,9
    have eq77 (X0 X1 X2 X3 : G) : (X0 ◇ X3) = (((X1 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ (X0 ◇ X3)) ◇ X1)) ◇ (X0 ◇ X3))) ◇ (X1 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ (X0 ◇ X3)) ◇ X1)) ◇ (X0 ◇ X3)))) ◇ (X3 ◇ X0)) := superpose eq6 eq8 -- superposition 8,6
    have eq238 (X0 X1 X2 X3 : G) : (((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ (X2 ◇ ((X3 ◇ ((X0 ◇ X1) ◇ X2)) ◇ (X1 ◇ X0)))) = X3 := superpose eq77 eq6 -- superposition 6,77
    have eq295 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ (X4 ◇ ((X5 ◇ (((X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)) ◇ X1)) ◇ (X1 ◇ X1)) ◇ X4)) ◇ X0))) = X5 := superpose eq6 eq238 -- superposition 238,6
    have eq1299 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (X0 ◇ (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X2) ◇ X0))) := superpose eq23 eq16 -- superposition 16,23
    have eq1382 (X0 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (X0 ◇ (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq77 eq1299 -- superposition 1299,77
    have eq2925 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X1 ◇ X1) ◇ (((X0 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X1))) := superpose eq36 eq295 -- superposition 295,36
    have eq3119 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) = X1 := superpose eq2925 eq9 -- superposition 9,2925
    have eq3120 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) := superpose eq2925 eq6 -- superposition 6,2925
    have eq3141 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq2925 eq3120 -- forward demodulation 3120,2925
    have eq3142 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) = X1 := superpose eq2925 eq3119 -- forward demodulation 3119,2925
    have eq3353 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) := superpose eq3141 eq22 -- superposition 22,3141
    have eq3474 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq3142 eq3353 -- forward demodulation 3353,3142
    have eq3598 (X0 X1 : G) : (X0 ◇ X0) = (X0 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq3474 eq1382 -- superposition 1382,3474
    have eq3838 (X0 X1 : G) : (X0 ◇ X0) = (X0 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq3474 eq3598 -- forward demodulation 3598,3474
    have eq4076 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = X0 := superpose eq3838 eq238 -- superposition 238,3838
    have eq4104 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq3474 eq4076 -- forward demodulation 4076,3474
    have eq4285 (X0 X1 : G) : (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0)) = (((((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ ((((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq4104 eq4104 -- superposition 4104,4104
    have eq4297 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0))) ◇ (X2 ◇ ((X3 ◇ (X0 ◇ X2)) ◇ (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0))))) = X3 := superpose eq4104 eq6 -- superposition 6,4104
    have eq4363 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0)) := superpose eq4297 eq4285 -- forward demodulation 4285,4297
    have eq4671 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq4363 eq4104 -- superposition 4104,4363
    have eq5159 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (X1 ◇ X1))) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)))) := superpose eq4671 eq30 -- superposition 30,4671
    have eq5240 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (X1 ◇ X1))) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X1 ◇ X1)))) := superpose eq4363 eq5159 -- forward demodulation 5159,4363
    have eq5278 (X0 X3 : G) : (X3 ◇ X3) = (X0 ◇ X0) := superpose eq9 eq5240 -- forward demodulation 5240,9
    have eq5748 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq5278 eq7 -- superposition 7,5278
    subsumption eq5748 eq5278
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)) ◇ X1))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq19 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (X2 ◇ ((X3 ◇ (((X4 ◇ X4) ◇ X1) ◇ X2)) ◇ X1))) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq24 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X2 ◇ ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X1 ◇ X1)))) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq27 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((X3 ◇ (X0 ◇ X0)) ◇ X1))) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq47 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X3 ◇ X3) ◇ (X4 ◇ ((X0 ◇ (((X5 ◇ X5) ◇ X6) ◇ X4)) ◇ X6))) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq19 eq19 -- superposition 19,19
  have eq53 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq19 eq47 -- forward demodulation 47,19
  have eq110 (X0 X1 X2 X3 : G) : ((X1 ◇ X0) ◇ (X2 ◇ X2)) = ((X3 ◇ X3) ◇ (X0 ◇ X1)) := superpose eq53 eq53 -- superposition 53,53
  have eq132 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))))) = X1 := superpose eq53 eq24 -- superposition 24,53
  have eq142 (X0 X1 X2 X3 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ (X0 ◇ X0)) = X1 := superpose eq53 eq132 -- forward demodulation 132,53
  have eq156 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq53 eq110 -- forward demodulation 110,53
  have eq157 (X0 X1 X3 : G) : ((X1 ◇ (X3 ◇ X3)) ◇ (X0 ◇ X0)) = X1 := superpose eq53 eq142 -- forward demodulation 142,53
  have eq158 (X1 X3 : G) : (X1 ◇ (X3 ◇ X3)) = X1 := superpose eq156 eq157 -- forward demodulation 157,156
  have eq168 (X0 X1 X3 X4 : G) : (((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X0 ◇ X1) ◇ ((X3 ◇ (X4 ◇ X4)) ◇ (X1 ◇ X0)))) = X3 := superpose eq53 eq27 -- superposition 27,53
  have eq169 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ X2))) ◇ (X0 ◇ ((X4 ◇ (X5 ◇ X5)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ X2))))) = X4 := superpose eq27 eq27 -- superposition 27,27
  have eq192 (X0 X1 X2 X3 : G) : (((X0 ◇ (X1 ◇ X1)) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) = X0 := superpose eq27 eq53 -- superposition 53,27
  have eq193 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X1) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ X1)) ◇ ((X4 ◇ X0) ◇ (X5 ◇ X5)))) = X4 := superpose eq27 eq24 -- superposition 24,27
  have eq208 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ X0) ◇ (X5 ◇ X5)) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ X1))) = X4 := superpose eq53 eq193 -- forward demodulation 193,53
  have eq209 (X0 X2 X3 : G) : ((X0 ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) = X0 := superpose eq158 eq192 -- forward demodulation 192,158
  have eq229 (X0 X1 X2 X3 X4 X5 : G) : (((X4 ◇ (X5 ◇ X5)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ X2))) ◇ X0) = X4 := superpose eq53 eq169 -- forward demodulation 169,53
  have eq230 (X0 X1 X3 X4 : G) : (((X3 ◇ (X4 ◇ X4)) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X3 := superpose eq53 eq168 -- forward demodulation 168,53
  have eq239 (X0 X1 X2 X4 X5 : G) : (((X4 ◇ X0) ◇ (X5 ◇ X5)) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ X1))) = X4 := superpose eq158 eq208 -- forward demodulation 208,158
  have eq254 (X0 X1 X2 X4 X5 : G) : (((X4 ◇ (X5 ◇ X5)) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2))) ◇ X0) = X4 := superpose eq158 eq229 -- forward demodulation 229,158
  have eq255 (X0 X1 X3 : G) : ((X3 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X3 := superpose eq158 eq230 -- forward demodulation 230,158
  have eq259 (X0 X1 X2 X4 : G) : ((X4 ◇ X0) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ X1))) = X4 := superpose eq156 eq239 -- forward demodulation 239,156
  have eq265 (X0 X1 X2 X4 : G) : ((X4 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2))) ◇ X0) = X4 := superpose eq158 eq254 -- forward demodulation 254,158
  have eq3260 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq259 eq7 -- superposition 7,259
  have eq3286 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq53 eq3260 -- forward demodulation 3260,53
  have eq3561 (X0 X1 X2 X3 : G) : (X0 ◇ (X2 ◇ ((X3 ◇ X3) ◇ X1))) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ X1))) := superpose eq255 eq7 -- superposition 7,255
  have eq3590 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ X2) = (X0 ◇ (X2 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq53 eq3561 -- forward demodulation 3561,53
  have eq3832 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ sK2) ◇ ((((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1))) ◇ sK1) ◇ sK2))) := superpose eq265 eq15 -- superposition 15,265
  have eq3885 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ (((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1))) ◇ sK1))) := superpose eq3286 eq3832 -- forward demodulation 3832,3286
  have eq3994 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1))) := superpose eq3590 eq3885 -- forward demodulation 3885,3590
  have eq4062 (X0 X1 : G) : sK0 ≠ ((sK0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq53 eq3994 -- forward demodulation 3994,53
  subsumption eq4062 eq209

set_option maxHeartbeats 1500000 in
theorem Equation70978107_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation70978107 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X1) ◇ (X2 ◇ X1))))) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X0 ◇ (X5 ◇ ((((X3 ◇ X4) ◇ (X0 ◇ ((X4 ◇ X2) ◇ (X3 ◇ X2)))) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1))))) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))) ◇ ((X4 ◇ (X3 ◇ X3)) ◇ (X5 ◇ (X0 ◇ (X4 ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))))))) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ ((X4 ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))) ◇ X0)))) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq17 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))) ◇ (X4 ◇ (X5 ◇ ((((X6 ◇ X7) ◇ (X4 ◇ ((X7 ◇ X3) ◇ (X6 ◇ X3)))) ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))) ◇ X0)))) = X5 := superpose eq6 eq8 -- superposition 8,6
    have eq19 (X0 X1 X2 X3 : G) : (X3 ◇ X2) = (((X3 ◇ X2) ◇ (X3 ◇ X2)) ◇ (((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2)))) ◇ (X3 ◇ X2))) := superpose eq6 eq8 -- superposition 8,6
    have eq34 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))) ◇ (((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X4 ◇ (X0 ◇ X0)))) = X4 := superpose eq6 eq9 -- superposition 9,6
    have eq35 (X0 X1 X2 X3 : G) : ((((X0 ◇ X1) ◇ (((X0 ◇ X2) ◇ (X0 ◇ X2)) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2)))) ◇ ((X0 ◇ X1) ◇ (((X0 ◇ X2) ◇ (X0 ◇ X2)) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2))))) ◇ ((((X1 ◇ X2) ◇ (X0 ◇ X2)) ◇ (X2 ◇ X2)) ◇ (X3 ◇ (X0 ◇ X1)))) = X3 := superpose eq6 eq9 -- superposition 9,6
    have eq63 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((((X2 ◇ X3) ◇ ((X1 ◇ X1) ◇ ((X3 ◇ X1) ◇ (X2 ◇ X1)))) ◇ (X0 ◇ X1)) ◇ (X4 ◇ (X0 ◇ X1)))) = X4 := superpose eq19 eq6 -- superposition 6,19
    have eq96 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X3) = ((((X1 ◇ X2) ◇ (((X3 ◇ (X0 ◇ X0)) ◇ (X4 ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0)))) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ (X0 ◇ X0)) ◇ (X4 ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0))))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ (X0 ◇ X0)) ◇ (X4 ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0)))))) := superpose eq6 eq10 -- superposition 10,6
    have eq117 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X3) = ((((X1 ◇ X2) ◇ (((X3 ◇ (X0 ◇ X0)) ◇ (X4 ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0)))) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ (X0 ◇ X0)) ◇ (X4 ◇ (X0 ◇ X0))) ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0))))) ◇ ((X3 ◇ (X0 ◇ X0)) ◇ (X4 ◇ (X0 ◇ X0)))) := superpose eq6 eq96 -- forward demodulation 96,6
    have eq154 (X0 X1 : G) : ((X1 ◇ X0) ◇ (X1 ◇ X0)) = (((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq63 eq8 -- superposition 8,63
    have eq269 (X0 X1 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) = ((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) := superpose eq154 eq154 -- superposition 154,154
    have eq272 (X0 X1 : G) : ((X1 ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X0 ◇ X0))) = (((X1 ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq154 eq154 -- superposition 154,154
    have eq273 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) = X1 := superpose eq154 eq6 -- superposition 6,154
    have eq290 (X0 X1 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) := superpose eq154 eq6 -- superposition 6,154
    have eq348 (X0 X1 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) = ((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) := superpose eq154 eq269 -- forward demodulation 269,154
    have eq351 (X0 X1 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) = ((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) := superpose eq154 eq348 -- forward demodulation 348,154
    have eq461 (X0 X1 X2 : G) : (((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X0)) ◇ (X2 ◇ (X1 ◇ X0)))) = X2 := superpose eq290 eq63 -- superposition 63,290
    have eq462 (X0 X1 : G) : (X1 ◇ X0) = (((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X0))) := superpose eq290 eq19 -- superposition 19,290
    have eq468 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq290 eq6 -- superposition 6,290
    have eq825 (X0 X1 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X0)) := superpose eq35 eq6 -- superposition 6,35
    have eq880 (X0 X1 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X0)) = (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) := superpose eq154 eq825 -- forward demodulation 825,154
    have eq898 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X0)) := superpose eq468 eq880 -- forward demodulation 880,468
    have eq1158 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = ((((X1 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0)))) ◇ ((X1 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0))))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq898 eq34 -- superposition 34,898
    have eq1174 (X0 X1 : G) : ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq898 eq6 -- superposition 6,898
    have eq1384 (X0 X1 X2 X3 X4 X5 : G) : ((((X2 ◇ X3) ◇ (((X1 ◇ (X4 ◇ X4)) ◇ (X0 ◇ (X4 ◇ X4))) ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4)))) ◇ ((X2 ◇ X3) ◇ (((X1 ◇ (X4 ◇ X4)) ◇ (X0 ◇ (X4 ◇ X4))) ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4))))) ◇ (((X1 ◇ (X4 ◇ X4)) ◇ (X0 ◇ (X4 ◇ X4))) ◇ (X5 ◇ (X0 ◇ X1)))) = X5 := superpose eq117 eq17 -- superposition 17,117
    have eq1385 (X0 X1 X2 X3 X4 : G) : (((X3 ◇ X4) ◇ (((X1 ◇ (X2 ◇ X2)) ◇ (X0 ◇ (X2 ◇ X2))) ◇ ((X4 ◇ X2) ◇ (X3 ◇ X2)))) ◇ ((X3 ◇ X4) ◇ (((X1 ◇ (X2 ◇ X2)) ◇ (X0 ◇ (X2 ◇ X2))) ◇ ((X4 ◇ X2) ◇ (X3 ◇ X2))))) = (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq117 eq6 -- superposition 6,117
    have eq1454 (X0 X1 X4 X5 : G) : ((((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (((X1 ◇ (X4 ◇ X4)) ◇ (X0 ◇ (X4 ◇ X4))) ◇ (X5 ◇ (X0 ◇ X1)))) = X5 := superpose eq1385 eq1384 -- forward demodulation 1384,1385
    have eq1498 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = (((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0)))) ◇ (X0 ◇ X0)) := superpose eq63 eq273 -- superposition 273,63
    have eq1861 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (X1 ◇ X2)) = (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ ((X0 ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ X0)) := superpose eq461 eq6 -- superposition 6,461
    have eq3719 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (X0 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq1174 eq34 -- superposition 34,1174
    have eq3774 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((((X2 ◇ X3) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X3 ◇ (X1 ◇ X1)) ◇ (X2 ◇ (X1 ◇ X1))))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) := superpose eq1174 eq63 -- superposition 63,1174
    have eq3870 (X0 X1 : G) : (X0 ◇ X0) = (((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) := superpose eq63 eq3774 -- forward demodulation 3774,63
    have eq3897 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) ◇ (X0 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq154 eq3719 -- forward demodulation 3719,154
    have eq3919 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq3870 eq3897 -- forward demodulation 3897,3870
    have eq3938 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq272 eq3919 -- forward demodulation 3919,272
    have eq4200 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ (X0 ◇ X0)))) = X2 := superpose eq3870 eq6 -- superposition 6,3870
    have eq4231 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((((X2 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X0) ◇ (X2 ◇ X0)))) ◇ ((X2 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X0) ◇ (X2 ◇ X0))))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq3870 eq117 -- superposition 117,3870
    have eq4295 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq1158 eq4231 -- forward demodulation 4231,1158
    have eq4306 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq351 eq4295 -- forward demodulation 4295,351
    have eq4309 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq154 eq4306 -- forward demodulation 4306,154
    have eq4519 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X0 ◇ X0)))) = X1 := superpose eq3938 eq6 -- superposition 6,3938
    have eq4538 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ (X0 ◇ X0)))) := superpose eq3938 eq462 -- superposition 462,3938
    have eq4577 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq4200 eq4538 -- forward demodulation 4538,4200
    have eq4794 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = (((X1 ◇ X1) ◇ X0) ◇ (X0 ◇ X0)) := superpose eq3870 eq4577 -- superposition 4577,3870
    have eq4804 (X0 X1 : G) : (X0 ◇ X1) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X1))) := superpose eq4577 eq6 -- superposition 6,4577
    have eq4845 (X0 : G) : ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X0)) = X0 := superpose eq4577 eq462 -- superposition 462,4577
    have eq4857 (X0 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) = X0 := superpose eq154 eq4845 -- forward demodulation 4845,154
    have eq5245 (X0 X1 X2 X3 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X3) ◇ ((X1 ◇ X1) ◇ ((X3 ◇ X1) ◇ (X2 ◇ X1)))) ◇ (X1 ◇ X1))) := superpose eq4309 eq19 -- superposition 19,4309
    have eq5275 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((((X1 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4)))) ◇ ((X1 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4))))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq4309 eq34 -- superposition 34,4309
    have eq5278 (X0 X1 X2 : G) : ((X2 ◇ X1) ◇ (X2 ◇ X1)) = ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq4309 eq6 -- superposition 6,4309
    have eq5307 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq4309 eq4577 -- superposition 4577,4309
    have eq5339 (X1 X2 : G) : ((X2 ◇ X1) ◇ (X2 ◇ X1)) = ((X1 ◇ X1) ◇ (X2 ◇ X2)) := superpose eq5307 eq5278 -- forward demodulation 5278,5307
    have eq5341 (X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((((X1 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4)))) ◇ ((X1 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4))))) ◇ ((X4 ◇ X4) ◇ (X4 ◇ X4))) := superpose eq5307 eq5275 -- forward demodulation 5275,5307
    have eq5348 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1))) := superpose eq1498 eq5245 -- forward demodulation 5245,1498
    have eq5379 (X1 X2 X3 X4 : G) : (X3 ◇ X3) = (((X1 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4)))) ◇ ((X1 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4))))) := superpose eq5307 eq5341 -- forward demodulation 5341,5307
    have eq5383 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ (X1 ◇ X1)) ◇ (X1 ◇ (X1 ◇ X1)))) := superpose eq5339 eq5348 -- forward demodulation 5348,5339
    have eq5394 (X0 X1 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) := superpose eq3938 eq5383 -- forward demodulation 5383,3938
    have eq5653 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) = ((X1 ◇ (X2 ◇ X2)) ◇ (X1 ◇ (X2 ◇ X2))) := superpose eq4309 eq5339 -- superposition 5339,4309
    have eq5667 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))))) = X2 := superpose eq5339 eq6 -- superposition 6,5339
    have eq5704 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq5339 eq4577 -- superposition 4577,5339
    have eq5730 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X1) = ((((X2 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4)))) ◇ ((X2 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4))))) ◇ (((X4 ◇ X4) ◇ (X4 ◇ X4)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) := superpose eq5339 eq34 -- superposition 34,5339
    have eq5755 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X1) = ((((X2 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4)))) ◇ ((X2 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4))))) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq5394 eq5730 -- forward demodulation 5730,5394
    have eq5787 (X1 X2 : G) : (X1 ◇ X1) = ((X1 ◇ (X2 ◇ X2)) ◇ (X1 ◇ (X2 ◇ X2))) := superpose eq5394 eq5653 -- forward demodulation 5653,5394
    have eq5794 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq5379 eq5755 -- forward demodulation 5755,5379
    have eq6499 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (X2 ◇ ((X0 ◇ X0) ◇ X1)))) = X2 := superpose eq4794 eq6 -- superposition 6,4794
    have eq6913 (X0 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq4577 eq4804 -- superposition 4804,4577
    have eq7213 (X0 X1 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1)) = X1 := superpose eq4309 eq4857 -- superposition 4857,4309
    have eq7533 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq5307 eq6 -- superposition 6,5307
    have eq8253 (X0 X1 X2 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((X2 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ X2)) := superpose eq5787 eq1861 -- superposition 1861,5787
    have eq8307 (X0 X1 X2 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((X2 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X2)) := superpose eq5307 eq8253 -- forward demodulation 8253,5307
    have eq8641 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq5794 eq6 -- superposition 6,5794
    have eq9021 (X0 X1 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ (X1 ◇ ((X0 ◇ X0) ◇ X0)))) = X1 := superpose eq6913 eq461 -- superposition 461,6913
    have eq9033 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ (X1 ◇ ((X0 ◇ X0) ◇ X0)))) = X1 := superpose eq5339 eq9021 -- forward demodulation 9021,5339
    have eq9041 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ ((X0 ◇ X0) ◇ X0)))) = X1 := superpose eq4804 eq9033 -- forward demodulation 9033,4804
    have eq9524 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X2 ◇ X0))) = X2 := superpose eq7213 eq6 -- superposition 6,7213
    have eq9957 (X0 X1 : G) : ((X1 ◇ X0) ◇ (X1 ◇ X0)) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq5794 eq7533 -- superposition 7533,5794
    have eq12740 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq9957 eq5704 -- superposition 5704,9957
    have eq18136 (X0 X1 : G) : (X1 ◇ X1) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ X0)) := superpose eq4200 eq6 -- superposition 6,4200
    have eq18671 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) = (((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X0) := superpose eq4519 eq4804 -- superposition 4804,4519
    have eq18672 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) := superpose eq5787 eq18671 -- forward demodulation 18671,5787
    have eq19192 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (X0 ◇ X0))) = ((X2 ◇ X2) ◇ (X1 ◇ (X2 ◇ X2))) := superpose eq18672 eq18672 -- superposition 18672,18672
    have eq21738 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ (X1 ◇ X1)) ◇ X2)) := superpose eq4309 eq18136 -- superposition 18136,4309
    have eq22477 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X0)))) = X2 := superpose eq5794 eq5667 -- superposition 5667,5794
    have eq22708 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X1))) := superpose eq12740 eq6499 -- superposition 6499,12740
    have eq22729 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1))) := superpose eq3870 eq22708 -- superposition 22708,3870
    have eq22762 (X0 X1 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ X0)) = X0 := superpose eq22708 eq6 -- superposition 6,22708
    have eq22837 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X1)) = X1 := superpose eq5339 eq22762 -- superposition 22762,5339
    have eq23578 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X2 ◇ (X1 ◇ X1)))) = X2 := superpose eq9957 eq22477 -- superposition 22477,9957
    have eq24316 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (X0 ◇ X0))) = X2 := superpose eq19192 eq9524 -- superposition 9524,19192
    have eq24980 (X0 X1 X2 : G) : ((X1 ◇ (X2 ◇ X2)) ◇ (X0 ◇ (X2 ◇ X2))) = (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X1)) := superpose eq1454 eq23578 -- superposition 23578,1454
    have eq25208 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) = ((X3 ◇ (X0 ◇ X0)) ◇ X3) := superpose eq21738 eq24316 -- superposition 24316,21738
    have eq25317 (X0 X3 : G) : (X0 ◇ X0) = ((X3 ◇ (X0 ◇ X0)) ◇ X3) := superpose eq8641 eq25208 -- forward demodulation 25208,8641
    have eq25447 (X0 X1 X2 : G) : (X1 ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1) ◇ (X0 ◇ X0))) := superpose eq25317 eq9524 -- superposition 9524,25317
    have eq25474 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ X0))) = (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ X0)) := superpose eq25317 eq9041 -- superposition 9041,25317
    have eq25490 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ X0)) := superpose eq22708 eq25474 -- forward demodulation 25474,22708
    have eq25500 (X0 X1 X2 : G) : (X1 ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X1)) := superpose eq22729 eq25447 -- forward demodulation 25447,22729
    have eq25570 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X1) = ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq25490 eq4200 -- superposition 4200,25490
    have eq25598 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0)) := superpose eq25500 eq25570 -- forward demodulation 25570,25500
    have eq25890 (X0 X1 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) ◇ X1)) = X1 := superpose eq25598 eq22837 -- superposition 22837,25598
    have eq25939 (X0 X1 : G) : ((X1 ◇ (X1 ◇ X1)) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1))) = X1 := superpose eq24980 eq25890 -- forward demodulation 25890,24980
    have eq25996 (X1 : G) : ((X1 ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) = X1 := superpose eq25317 eq25939 -- forward demodulation 25939,25317
    have eq26005 (X1 : G) : (X1 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) = X1 := superpose eq4577 eq25996 -- forward demodulation 25996,4577
    have eq26020 (X0 X1 : G) : (X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X1 := superpose eq4309 eq26005 -- superposition 26005,4309
    have eq26036 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq26005 eq8307 -- superposition 8307,26005
    have eq26080 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq26036 eq26020 -- forward demodulation 26020,26036
    have eq26319 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq26080 eq5794 -- superposition 5794,26080
    have eq26855 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq26319 eq7 -- superposition 7,26319
    subsumption eq26855 eq26319
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ ((X3 ◇ X1) ◇ (X2 ◇ X1))))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq19 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X3) ◇ (X4 ◇ ((X3 ◇ X1) ◇ (X2 ◇ X1))))) = X4 := superpose eq8 eq7 -- superposition 7,8
  have eq24 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X1) ◇ (X3 ◇ ((X0 ◇ X0) ◇ (X2 ◇ X1))))) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq25 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))) ◇ ((X4 ◇ (X3 ◇ X3)) ◇ (X5 ◇ (X0 ◇ (X4 ◇ ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))))))))) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq27 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ ((X2 ◇ X1) ◇ (X0 ◇ X0))))) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq30 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ (X0 ◇ X0)))) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq32 (X0 X1 X2 X3 : G) : ((X3 ◇ X1) ◇ (X2 ◇ X1)) = ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X0))) := superpose eq8 eq7 -- superposition 7,8
  have eq48 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq8 eq30 -- superposition 30,8
  have eq124 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq48 eq15 -- superposition 15,48
  have eq199 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2))) := superpose eq24 eq30 -- superposition 30,24
  have eq207 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X3 ◇ X3)) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X3 ◇ X3)) ◇ sK1) ◇ sK2))) := superpose eq48 eq124 -- superposition 124,48
  have eq231 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X4 ◇ (((X3 ◇ X3) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1))))) = X4 := superpose eq48 eq27 -- superposition 27,48
  have eq253 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X0))) = ((X3 ◇ X2) ◇ (X1 ◇ X1)) := superpose eq8 eq27 -- superposition 27,8
  have eq266 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = ((X3 ◇ X3) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X2))) := superpose eq27 eq30 -- superposition 30,27
  have eq268 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X2 ◇ X2) ◇ ((X0 ◇ X1) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) := superpose eq27 eq19 -- superposition 19,27
  have eq279 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X2) ◇ (X0 ◇ X2)) := superpose eq32 eq268 -- forward demodulation 268,32
  have eq282 (X1 X2 X3 : G) : (X3 ◇ X2) = ((X3 ◇ X2) ◇ (X1 ◇ X1)) := superpose eq266 eq253 -- forward demodulation 253,266
  have eq284 (X1 X2 X3 X4 : G) : (X4 ◇ (((X3 ◇ X3) ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1))) = X4 := superpose eq199 eq231 -- forward demodulation 231,199
  have eq285 (X2 X3 X4 : G) : (X4 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X2))) = X4 := superpose eq282 eq284 -- forward demodulation 284,282
  have eq286 (X3 X4 : G) : (X4 ◇ (X3 ◇ X3)) = X4 := superpose eq282 eq285 -- forward demodulation 285,282
  have eq302 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ sK0) ◇ sK2) ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ sK1) ◇ sK2))) := superpose eq48 eq207 -- superposition 207,48
  have eq312 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ sK0) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ sK1))) := superpose eq279 eq302 -- forward demodulation 302,279
  have eq315 (X0 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ (X0 ◇ X0)) ◇ sK0) ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ (X0 ◇ X0)) ◇ sK1))) := superpose eq282 eq312 -- forward demodulation 312,282
  have eq318 (X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ sK0) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ sK1))) := superpose eq282 eq315 -- forward demodulation 315,282
  have eq321 (X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ ((X2 ◇ X2) ◇ sK1))) := superpose eq282 eq318 -- forward demodulation 318,282
  have eq337 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ (X2 ◇ X2))) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) = ((X3 ◇ X3) ◇ (X0 ◇ (X5 ◇ X5))) := superpose eq30 eq32 -- superposition 32,30
  have eq362 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq32 eq24 -- superposition 24,32
  have eq426 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq279 eq362 -- forward demodulation 362,279
  have eq434 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ X0) = ((((X1 ◇ X1) ◇ (X0 ◇ (X2 ◇ X2))) ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) := superpose eq286 eq337 -- forward demodulation 337,286
  have eq456 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ X0) = (((X1 ◇ X1) ◇ (X0 ◇ (X2 ◇ X2))) ◇ (X4 ◇ X4)) := superpose eq279 eq434 -- forward demodulation 434,279
  have eq475 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X0 ◇ (X2 ◇ X2))) = ((X3 ◇ X3) ◇ X0) := superpose eq282 eq456 -- forward demodulation 456,282
  have eq488 (X0 X2 X3 : G) : ((X3 ◇ X3) ◇ X0) = ((X2 ◇ X2) ◇ X0) := superpose eq426 eq475 -- forward demodulation 475,426
  have eq1630 (X0 X1 X2 X3 : G) : ((X0 ◇ X2) ◇ X3) = ((X0 ◇ X1) ◇ (X3 ◇ (X1 ◇ X2))) := superpose eq279 eq279 -- superposition 279,279
  have eq1686 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (X5 ◇ ((X2 ◇ X3) ◇ (X1 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4)))))) = ((((X2 ◇ X3) ◇ (X1 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4)))) ◇ ((X2 ◇ X3) ◇ (X1 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4))))) ◇ ((X5 ◇ (X4 ◇ X4)) ◇ (X0 ◇ X1))) := superpose eq279 eq25 -- superposition 25,279
  have eq1743 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (X5 ◇ ((X2 ◇ X3) ◇ (X1 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4)))))) = ((X0 ◇ X1) ◇ (X5 ◇ (X4 ◇ X4))) := superpose eq426 eq1686 -- forward demodulation 1686,426
  have eq1807 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (X5 ◇ ((X2 ◇ X3) ◇ (X1 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4)))))) = ((X0 ◇ X1) ◇ X5) := superpose eq286 eq1743 -- forward demodulation 1743,286
  have eq1842 (X0 X1 X2 X3 X5 : G) : ((X0 ◇ X1) ◇ X5) = (X0 ◇ (X5 ◇ ((X2 ◇ X3) ◇ (X1 ◇ (X3 ◇ X2))))) := superpose eq279 eq1807 -- forward demodulation 1807,279
  have eq1860 (X0 X1 X2 X5 : G) : ((X0 ◇ X1) ◇ X5) = (X0 ◇ (X5 ◇ ((X2 ◇ X2) ◇ X1))) := superpose eq1630 eq1842 -- forward demodulation 1842,1630
  have eq4047 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X1) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq488 eq321 -- superposition 321,488
  have eq4199 (X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X1 ◇ X1) ◇ sK0)) := superpose eq1860 eq4047 -- forward demodulation 4047,1860
  have eq4331 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq426 eq4199 -- forward demodulation 4199,426
  subsumption eq4331 eq286

set_option maxHeartbeats 1500000 in
theorem Equation73169267_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73169267 G) : Equation42323216 G := by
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
  have eq7 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3)))) = X0 := mod_symm (h ..)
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
  have eq26 : sK0 ≠ sKf9 := mod_symm eq22 -- definition folding 22
  have eq31 : (sK1 ◇ sK1) = sKf3 := mod_symm eq9 -- definition folding 9
  have eq36 : (sKf3 ◇ sK0) = sKf4 := mod_symm eq11 -- definition folding 11
  have eq41 : (sKf4 ◇ sK2) = sKf5 := mod_symm eq13 -- definition folding 13
  have eq46 : (sKf3 ◇ sK1) = sKf6 := mod_symm eq15 -- definition folding 15
  have eq51 : (sKf6 ◇ sK2) = sKf7 := mod_symm eq17 -- definition folding 17
  have eq56 : (sKf5 ◇ sKf7) = sKf8 := mod_symm eq19 -- definition folding 19
  have eq61 : (sK1 ◇ sKf8) = sKf9 := mod_symm eq21 -- definition folding 21
  have eq63 (X0 X1 X2 : G) : (sKf3 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X2) ◇ (X1 ◇ X2)))) = X0 := superpose eq31 eq7 -- superposition 7,31
  have eq67 (X0 X1 : G) : sK1 = ((X0 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ (sKf3 ◇ (X1 ◇ sK1)))) := superpose eq31 eq7 -- superposition 7,31
  have eq68 (X0 X1 : G) : sK1 = ((X0 ◇ X0) ◇ (((sK1 ◇ sK1) ◇ X1) ◇ (sKf9 ◇ (X1 ◇ sKf8)))) := superpose eq61 eq7 -- superposition 7,61
  have eq71 (X0 X1 : G) : sKf4 = ((X0 ◇ X0) ◇ (((sKf4 ◇ sKf4) ◇ X1) ◇ (sKf5 ◇ (X1 ◇ sK2)))) := superpose eq41 eq7 -- superposition 7,41
  have eq74 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ (((X0 ◇ X0) ◇ X4) ◇ ((X0 ◇ X5) ◇ (X4 ◇ X5)))) ◇ X0))) = X2 := superpose eq7 eq7 -- superposition 7,7
  have eq82 (X0 X1 X2 X3 : G) : ((X0 ◇ X2) ◇ (X3 ◇ X2)) = ((X1 ◇ X1) ◇ (((((X0 ◇ X2) ◇ (X3 ◇ X2)) ◇ ((X0 ◇ X2) ◇ (X3 ◇ X2))) ◇ ((X0 ◇ X0) ◇ X3)) ◇ X0)) := superpose eq7 eq7 -- superposition 7,7
  have eq83 (X0 X1 : G) : sK1 = ((X0 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ (sKf9 ◇ (X1 ◇ sKf8)))) := superpose eq31 eq68 -- forward demodulation 68,31
  have eq129 (X0 X1 : G) : sK1 = (sKf3 ◇ ((sKf3 ◇ X0) ◇ ((sK1 ◇ X1) ◇ (X0 ◇ X1)))) := superpose eq31 eq63 -- superposition 63,31
  have eq132 (X0 X1 X2 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ X2) ◇ (((sKf3 ◇ X1) ◇ (sKf9 ◇ (X1 ◇ sKf8))) ◇ X2)))) = X0 := superpose eq83 eq63 -- superposition 63,83
  have eq148 (X0 : G) : sKf6 = (sKf3 ◇ (((sKf6 ◇ sKf6) ◇ X0) ◇ (sKf7 ◇ (X0 ◇ sK2)))) := superpose eq51 eq63 -- superposition 63,51
  have eq530 (X0 X1 : G) : sKf4 = ((X0 ◇ X0) ◇ (sK1 ◇ (sKf5 ◇ (((sKf3 ◇ X1) ◇ (sKf3 ◇ (X1 ◇ sK1))) ◇ sK2)))) := superpose eq67 eq71 -- superposition 71,67
  have eq618 (X0 : G) : sK1 = (sKf3 ◇ (sKf6 ◇ ((sK1 ◇ X0) ◇ (sK1 ◇ X0)))) := superpose eq46 eq129 -- superposition 129,46
  have eq1624 : sKf6 = (sKf3 ◇ (((sKf6 ◇ sKf6) ◇ sKf6) ◇ (sKf7 ◇ sKf7))) := superpose eq51 eq148 -- superposition 148,51
  have eq1651 : sKf6 = (sKf3 ◇ (((sKf6 ◇ sKf6) ◇ sKf6) ◇ (sKf7 ◇ sKf7))) := mod_symm eq1624 -- definition folding 1624
  have eq2336 (X0 X1 X2 : G) : sKf3 = ((X1 ◇ X1) ◇ (((sKf3 ◇ sKf3) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0))) := superpose eq63 eq74 -- superposition 74,63
  have eq3215 (X0 X1 : G) : ((sKf3 ◇ X0) ◇ ((sKf3 ◇ (sKf3 ◇ sK1)) ◇ X0)) = ((X1 ◇ X1) ◇ (sK1 ◇ sKf3)) := superpose eq67 eq82 -- superposition 82,67
  have eq3261 (X0 X1 : G) : ((X1 ◇ X1) ◇ (sK1 ◇ sKf3)) = ((sKf3 ◇ X0) ◇ ((sKf3 ◇ sKf6) ◇ X0)) := superpose eq46 eq3215 -- forward demodulation 3215,46
  have eq4603 (X0 X1 X2 X3 : G) : sKf3 = ((X3 ◇ X3) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ (((X0 ◇ X0) ◇ X2) ◇ (X1 ◇ X2)))) := superpose eq74 eq2336 -- superposition 2336,74
  have eq4745 (X0 : G) : (X0 ◇ X0) = sKf3 := superpose eq7 eq4603 -- forward demodulation 4603,7
  have eq4893 (X0 : G) : (sKf3 ◇ (((X0 ◇ X0) ◇ X0) ◇ sKf3)) = X0 := superpose eq4745 eq63 -- superposition 63,4745
  have eq4914 : sK1 = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq4745 eq618 -- superposition 618,4745
  have eq5116 (X0 : G) : (sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) = X0 := superpose eq4745 eq4893 -- forward demodulation 4893,4745
  have eq5377 : sK1 = (sKf3 ◇ (sKf6 ◇ sKf3)) := mod_symm eq4914 -- definition folding 4914
  have eq5387 (X0 : G) : ((sKf3 ◇ X0) ◇ ((sKf3 ◇ sKf6) ◇ X0)) = (sKf3 ◇ (sK1 ◇ sKf3)) := superpose eq4745 eq3261 -- forward demodulation 3261,4745
  have eq6672 (X0 X1 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ X1) ◇ (((sKf3 ◇ sK1) ◇ (sKf9 ◇ sKf9)) ◇ X1)))) = X0 := superpose eq61 eq132 -- superposition 132,61
  have eq6739 (X0 X1 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ X1) ◇ (((sKf3 ◇ sK1) ◇ sKf3) ◇ X1)))) = X0 := superpose eq4745 eq6672 -- forward demodulation 6672,4745
  have eq6875 (X0 X1 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ X1) ◇ ((sKf6 ◇ sKf3) ◇ X1)))) = X0 := superpose eq46 eq6739 -- forward demodulation 6739,46
  have eq7242 : sK0 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq36 eq5116 -- superposition 5116,36
  have eq7267 : (((sKf6 ◇ sKf6) ◇ sKf6) ◇ (sKf7 ◇ sKf7)) = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq1651 eq5116 -- superposition 5116,1651
  have eq7366 : sK1 = (((sKf6 ◇ sKf6) ◇ sKf6) ◇ (sKf7 ◇ sKf7)) := superpose eq5377 eq7267 -- forward demodulation 7267,5377
  have eq7405 : sK1 = (((sKf6 ◇ sKf6) ◇ sKf6) ◇ sKf3) := superpose eq4745 eq7366 -- forward demodulation 7366,4745
  have eq7425 : sK1 = ((sKf3 ◇ sKf6) ◇ sKf3) := superpose eq4745 eq7405 -- forward demodulation 7405,4745
  have eq7443 : sK0 = (sKf3 ◇ (sKf4 ◇ sKf3)) := mod_symm eq7242 -- definition folding 7242
  have eq7448 : sK1 = ((sKf3 ◇ sKf6) ◇ sKf3) := mod_symm eq7425 -- definition folding 7425
  have eq7558 : ((sKf3 ◇ sKf3) ◇ sK1) = (sKf3 ◇ (sK1 ◇ sKf3)) := superpose eq7448 eq5387 -- superposition 5387,7448
  have eq7595 : (sKf3 ◇ sK1) = (sKf3 ◇ (sK1 ◇ sKf3)) := superpose eq4745 eq7558 -- forward demodulation 7558,4745
  have eq7608 : sKf6 = (sKf3 ◇ (sK1 ◇ sKf3)) := superpose eq46 eq7595 -- forward demodulation 7595,46
  have eq7744 : (sKf6 ◇ sKf3) = (sKf3 ◇ (sK1 ◇ sKf3)) := superpose eq4745 eq6875 -- superposition 6875,4745
  have eq8100 : sKf6 = (sKf3 ◇ (sK1 ◇ sKf3)) := mod_symm eq7608 -- definition folding 7608
  have eq8512 (X1 : G) : sKf4 = (sKf3 ◇ (sK1 ◇ (sKf5 ◇ (((sKf3 ◇ X1) ◇ (sKf3 ◇ (X1 ◇ sK1))) ◇ sK2)))) := superpose eq4745 eq530 -- forward demodulation 530,4745
  have eq8513 : sKf6 = (sKf6 ◇ sKf3) := superpose eq8100 eq7744 -- forward demodulation 7744,8100
  have eq8517 : sKf6 = (sKf6 ◇ sKf3) := mod_symm eq8513 -- definition folding 8513
  have eq8574 : sKf4 = (sKf3 ◇ (sK1 ◇ (sKf5 ◇ (((sKf3 ◇ sK1) ◇ (sKf3 ◇ sKf3)) ◇ sK2)))) := superpose eq31 eq8512 -- superposition 8512,31
  have eq8645 : sKf4 = (sKf3 ◇ (sK1 ◇ (sKf5 ◇ (((sKf3 ◇ sK1) ◇ sKf3) ◇ sK2)))) := superpose eq4745 eq8574 -- forward demodulation 8574,4745
  have eq8693 : sKf4 = (sKf3 ◇ (sK1 ◇ (sKf5 ◇ ((sKf6 ◇ sKf3) ◇ sK2)))) := superpose eq46 eq8645 -- forward demodulation 8645,46
  have eq8829 : sKf4 = (sKf3 ◇ (sK1 ◇ (sKf5 ◇ (sKf6 ◇ sK2)))) := superpose eq8517 eq8693 -- forward demodulation 8693,8517
  have eq8830 : sKf4 = (sKf3 ◇ (sK1 ◇ (sKf5 ◇ sKf7))) := superpose eq51 eq8829 -- forward demodulation 8829,51
  have eq8831 : sKf4 = (sKf3 ◇ (sK1 ◇ sKf8)) := superpose eq56 eq8830 -- forward demodulation 8830,56
  have eq8832 : sKf4 = (sKf3 ◇ sKf9) := superpose eq61 eq8831 -- forward demodulation 8831,61
  have eq8966 : sKf4 = (sKf3 ◇ sKf9) := mod_symm eq8832 -- definition folding 8832
  have eq8988 : sKf9 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq8966 eq5116 -- superposition 5116,8966
  have eq9035 : sK0 = sKf9 := superpose eq7443 eq8988 -- forward demodulation 8988,7443
  subsumption eq9035 eq26

set_option maxHeartbeats 1500000 in
theorem Equation73179688_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73179688 G) : Equation42323216 G := by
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
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((X0 ◇ X3) ◇ (X1 ◇ X3)))) = X0 := mod_symm (h ..)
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
  have eq23 (X0 X1 X2 : G) : (sKf3 ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((X1 ◇ X2) ◇ (sK1 ◇ X2)))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq24 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2)))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq26 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ (X1 ◇ (((X4 ◇ X4) ◇ X3) ◇ ((X0 ◇ X5) ◇ (X3 ◇ X5))))))) := superpose eq6 eq6 -- superposition 6,6
  have eq35 (X0 X1 : G) : (sKf3 ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((X1 ◇ sK1) ◇ sKf3))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq36 (X0 X1 : G) : ((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((X1 ◇ sKf8) ◇ sKf9))) = X1 := superpose eq21 eq6 -- superposition 6,21
  have eq42 (X0 X1 : G) : (sKf3 ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((X1 ◇ sKf8) ◇ sKf9))) = X1 := superpose eq9 eq36 -- forward demodulation 36,9
  have eq43 (X0 : G) : (sKf3 ◇ ((sKf3 ◇ sK1) ◇ ((X0 ◇ sK1) ◇ sKf3))) = X0 := superpose eq9 eq35 -- superposition 35,9
  have eq48 (X0 : G) : (sKf3 ◇ (sKf6 ◇ ((X0 ◇ sK1) ◇ sKf3))) = X0 := superpose eq15 eq43 -- forward demodulation 43,15
  have eq50 : sKf3 = (sKf3 ◇ (sKf6 ◇ (sKf6 ◇ sKf3))) := superpose eq15 eq48 -- superposition 48,15
  have eq65 (X0 : G) : (sKf3 ◇ ((sKf3 ◇ sK1) ◇ ((X0 ◇ sKf8) ◇ sKf9))) = X0 := superpose eq9 eq42 -- superposition 42,9
  have eq69 (X0 : G) : (sKf3 ◇ (sKf6 ◇ ((X0 ◇ sKf8) ◇ sKf9))) = X0 := superpose eq15 eq65 -- forward demodulation 65,15
  have eq70 : sK1 = (sKf3 ◇ (sKf6 ◇ (sKf9 ◇ sKf9))) := superpose eq21 eq69 -- superposition 69,21
  have eq79 (X0 X1 : G) : (sKf3 ◇ ((sKf3 ◇ sK1) ◇ ((X0 ◇ X1) ◇ (sK1 ◇ X1)))) = X0 := superpose eq9 eq23 -- superposition 23,9
  have eq89 (X0 : G) : sKf3 = (sKf3 ◇ (((X0 ◇ X0) ◇ sK1) ◇ (sKf3 ◇ (sK1 ◇ (sKf6 ◇ (sKf6 ◇ sKf3)))))) := superpose eq50 eq23 -- superposition 23,50
  have eq105 (X0 X1 : G) : (sKf3 ◇ (sKf6 ◇ ((X0 ◇ X1) ◇ (sK1 ◇ X1)))) = X0 := superpose eq15 eq79 -- forward demodulation 79,15
  have eq185 (X0 X1 : G) : ((sK0 ◇ sK0) ◇ (sKf4 ◇ ((X0 ◇ X1) ◇ (sK0 ◇ X1)))) = X0 := superpose eq11 eq24 -- superposition 24,11
  have eq239 (X0 : G) : sKf4 = ((X0 ◇ X0) ◇ ((sKf3 ◇ X0) ◇ (sKf5 ◇ (X0 ◇ sK2)))) := superpose eq13 eq24 -- superposition 24,13
  have eq617 : sKf4 = ((sKf6 ◇ sKf6) ◇ ((sKf3 ◇ sKf6) ◇ (sKf5 ◇ sKf7))) := superpose eq17 eq239 -- superposition 239,17
  have eq627 : sKf4 = ((sKf6 ◇ sKf6) ◇ ((sKf3 ◇ sKf6) ◇ sKf8)) := superpose eq19 eq617 -- forward demodulation 617,19
  have eq2043 (X0 X1 : G) : (sK1 ◇ sK1) = ((sKf3 ◇ sKf3) ◇ (((X1 ◇ X1) ◇ sKf3) ◇ (X0 ◇ X0))) := superpose eq23 eq26 -- superposition 26,23
  have eq2060 (X0 X1 : G) : sKf3 = ((sKf3 ◇ sKf3) ◇ (((X1 ◇ X1) ◇ sKf3) ◇ (X0 ◇ X0))) := superpose eq9 eq2043 -- forward demodulation 2043,9
  have eq2064 (X0 : G) : (X0 ◇ X0) = ((sKf3 ◇ sKf3) ◇ sKf3) := superpose eq2060 eq24 -- superposition 24,2060
  have eq2086 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq2064 eq2064 -- superposition 2064,2064
  have eq2469 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((sKf3 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2)))) = X2 := superpose eq2086 eq24 -- superposition 24,2086
  have eq2473 (X0 X1 : G) : (sKf3 ◇ (sKf6 ◇ ((X0 ◇ X0) ◇ (sK1 ◇ X1)))) = X1 := superpose eq2086 eq105 -- superposition 105,2086
  have eq2510 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((sKf3 ◇ X1) ◇ (X0 ◇ X0))) = X1 := superpose eq2086 eq24 -- superposition 24,2086
  have eq2515 (X0 : G) : sK0 = ((sK0 ◇ sK0) ◇ (sKf4 ◇ (X0 ◇ X0))) := superpose eq2086 eq185 -- superposition 185,2086
  have eq2540 (X0 : G) : sKf3 = (X0 ◇ X0) := superpose eq2086 eq9 -- superposition 9,2086
  have eq2628 : sK0 = ((sK0 ◇ sK0) ◇ (sKf4 ◇ sKf3)) := superpose eq2540 eq2515 -- forward demodulation 2515,2540
  have eq2630 (X1 : G) : ((X1 ◇ X1) ◇ ((sKf3 ◇ X1) ◇ sKf3)) = X1 := superpose eq2540 eq2510 -- forward demodulation 2510,2540
  have eq2667 (X1 : G) : (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sK1 ◇ X1)))) = X1 := superpose eq2540 eq2473 -- forward demodulation 2473,2540
  have eq2671 (X1 X2 : G) : ((X1 ◇ X1) ◇ ((sKf3 ◇ X1) ◇ (sKf3 ◇ (X1 ◇ X2)))) = X2 := superpose eq2540 eq2469 -- forward demodulation 2469,2540
  have eq2790 : sK0 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq2540 eq2628 -- forward demodulation 2628,2540
  have eq2792 (X1 : G) : (sKf3 ◇ ((sKf3 ◇ X1) ◇ sKf3)) = X1 := superpose eq2540 eq2630 -- forward demodulation 2630,2540
  have eq2816 (X1 X2 : G) : (sKf3 ◇ ((sKf3 ◇ X1) ◇ (sKf3 ◇ (X1 ◇ X2)))) = X2 := superpose eq2540 eq2671 -- forward demodulation 2671,2540
  have eq2965 : sKf3 = (sKf3 ◇ ((sKf3 ◇ sK1) ◇ (sKf3 ◇ (sK1 ◇ (sKf6 ◇ (sKf6 ◇ sKf3)))))) := superpose eq2540 eq89 -- superposition 89,2540
  have eq3126 : sK1 = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq2540 eq70 -- superposition 70,2540
  have eq3211 : sKf3 = (sKf6 ◇ (sKf6 ◇ sKf3)) := superpose eq2816 eq2965 -- forward demodulation 2965,2816
  have eq3419 : sKf6 = (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sK1 ◇ (sKf6 ◇ sKf3))))) := superpose eq3211 eq105 -- superposition 105,3211
  have eq3423 : sKf6 = (sKf6 ◇ sKf3) := superpose eq2667 eq3419 -- forward demodulation 3419,2667
  have eq3455 : sK1 = (sKf3 ◇ sKf6) := superpose eq3423 eq3126 -- superposition 3126,3423
  have eq3501 : sKf4 = ((sKf6 ◇ sKf6) ◇ (sK1 ◇ sKf8)) := superpose eq3455 eq627 -- superposition 627,3455
  have eq3541 : sKf4 = ((sKf6 ◇ sKf6) ◇ sKf9) := superpose eq21 eq3501 -- forward demodulation 3501,21
  have eq3553 : sKf4 = (sKf3 ◇ sKf9) := superpose eq2540 eq3541 -- forward demodulation 3541,2540
  have eq4619 : sKf9 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq3553 eq2792 -- superposition 2792,3553
  have eq4665 : sK0 = sKf9 := superpose eq2790 eq4619 -- forward demodulation 4619,2790
  subsumption eq4665 eq22

set_option maxHeartbeats 1500000 in
theorem Equation73180065_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73180065 G) : Equation42323216 G := by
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
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3)))) = X0 := mod_symm (h ..)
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
  have eq23 (X0 X1 X2 : G) : (sKf3 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2)))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq35 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ sK1) ◇ ((X1 ◇ sK1) ◇ sKf3))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq36 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ ((X1 ◇ sKf8) ◇ sKf9))) = X1 := superpose eq21 eq6 -- superposition 6,21
  have eq43 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ sK1) ◇ ((X1 ◇ sKf8) ◇ sKf9))) = X1 := superpose eq9 eq36 -- forward demodulation 36,9
  have eq44 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf6 ◇ ((X1 ◇ sK1) ◇ sKf3))) = X1 := superpose eq15 eq35 -- forward demodulation 35,15
  have eq46 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf6 ◇ ((X1 ◇ sKf8) ◇ sKf9))) = X1 := superpose eq15 eq43 -- forward demodulation 43,15
  have eq47 (X0 : G) : (sKf3 ◇ (sKf6 ◇ ((X0 ◇ sK1) ◇ sKf3))) = X0 := superpose eq9 eq44 -- superposition 44,9
  have eq48 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ (sKf6 ◇ (sKf3 ◇ sKf3))) := superpose eq9 eq44 -- superposition 44,9
  have eq49 (X0 : G) : sKf3 = ((X0 ◇ X0) ◇ (sKf6 ◇ (sKf6 ◇ sKf3))) := superpose eq15 eq44 -- superposition 44,15
  have eq50 (X0 X1 : G) : ((X0 ◇ sK1) ◇ sKf3) = ((X1 ◇ X1) ◇ (((sKf6 ◇ sKf6) ◇ sKf6) ◇ X0)) := superpose eq44 eq6 -- superposition 6,44
  have eq54 : sK1 = (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ sKf3))) := superpose eq9 eq47 -- superposition 47,9
  have eq55 : sKf3 = (sKf3 ◇ (sKf6 ◇ (sKf6 ◇ sKf3))) := superpose eq15 eq47 -- superposition 47,15
  have eq59 (X0 X1 : G) : sKf3 = ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (sK1 ◇ (X1 ◇ (sKf6 ◇ (sKf3 ◇ sKf3)))))) := superpose eq54 eq6 -- superposition 6,54
  have eq66 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (sK1 ◇ (X1 ◇ (sKf6 ◇ (sKf3 ◇ sKf3)))))) := superpose eq48 eq6 -- superposition 6,48
  have eq67 (X2 : G) : (X2 ◇ X2) = sKf3 := superpose eq59 eq66 -- forward demodulation 66,59
  have eq74 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (sKf3 ◇ (X1 ◇ X2)))) = X2 := superpose eq67 eq6 -- superposition 6,67
  have eq77 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ sKf3)) = X1 := superpose eq67 eq6 -- superposition 6,67
  have eq79 : sK1 = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq67 eq54 -- superposition 54,67
  have eq81 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ sKf3)) = X1 := superpose eq67 eq77 -- forward demodulation 77,67
  have eq82 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ (sKf3 ◇ (X1 ◇ X2)))) = X2 := superpose eq67 eq74 -- forward demodulation 74,67
  have eq85 (X1 : G) : (sKf3 ◇ ((sKf3 ◇ X1) ◇ sKf3)) = X1 := superpose eq67 eq81 -- forward demodulation 81,67
  have eq86 (X1 X2 : G) : (sKf3 ◇ ((sKf3 ◇ X1) ◇ (sKf3 ◇ (X1 ◇ X2)))) = X2 := superpose eq67 eq82 -- forward demodulation 82,67
  have eq94 : sK0 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq11 eq85 -- superposition 85,11
  have eq98 : (sKf6 ◇ (sKf6 ◇ sKf3)) = (sKf3 ◇ (sKf3 ◇ sKf3)) := superpose eq55 eq85 -- superposition 85,55
  have eq100 (X0 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (sKf3 ◇ (X0 ◇ sKf3)) := superpose eq85 eq85 -- superposition 85,85
  have eq107 : (sKf3 ◇ sKf3) = (sKf6 ◇ (sKf6 ◇ sKf3)) := superpose eq67 eq98 -- forward demodulation 98,67
  have eq111 : sKf3 = (sKf6 ◇ (sKf6 ◇ sKf3)) := superpose eq67 eq107 -- forward demodulation 107,67
  have eq126 (X0 X1 : G) : sKf6 = ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (sKf3 ◇ (X1 ◇ (sKf6 ◇ sKf3))))) := superpose eq111 eq6 -- superposition 6,111
  have eq127 (X0 X1 : G) : sKf6 = ((X0 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ (sKf3 ◇ (X1 ◇ (sKf6 ◇ sKf3))))) := superpose eq67 eq126 -- forward demodulation 126,67
  have eq129 (X1 : G) : sKf6 = (sKf3 ◇ ((sKf3 ◇ X1) ◇ (sKf3 ◇ (X1 ◇ (sKf6 ◇ sKf3))))) := superpose eq67 eq127 -- forward demodulation 127,67
  have eq130 : sKf6 = (sKf6 ◇ sKf3) := superpose eq86 eq129 -- forward demodulation 129,86
  have eq132 : sK1 = (sKf3 ◇ sKf6) := superpose eq130 eq79 -- superposition 79,130
  have eq197 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ (sKf6 ◇ (sKf6 ◇ sKf3))) ◇ sKf3))) = X2 := superpose eq49 eq6 -- superposition 6,49
  have eq200 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ sKf3) ◇ sKf3))) = X2 := superpose eq111 eq197 -- forward demodulation 197,111
  have eq205 (X0 X2 : G) : ((X0 ◇ X0) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ ((X2 ◇ sKf3) ◇ sKf3))) = X2 := superpose eq67 eq200 -- forward demodulation 200,67
  have eq209 (X0 X2 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ ((X2 ◇ sKf3) ◇ sKf3))) = X2 := superpose eq100 eq205 -- forward demodulation 205,100
  have eq211 (X0 X2 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ sKf3) ◇ ((X2 ◇ sKf3) ◇ sKf3))) = X2 := superpose eq67 eq209 -- forward demodulation 209,67
  have eq212 (X0 X2 : G) : ((X0 ◇ X0) ◇ (sKf3 ◇ ((X2 ◇ sKf3) ◇ sKf3))) = X2 := superpose eq67 eq211 -- forward demodulation 211,67
  have eq213 (X2 : G) : (sKf3 ◇ (sKf3 ◇ ((X2 ◇ sKf3) ◇ sKf3))) = X2 := superpose eq67 eq212 -- forward demodulation 212,67
  have eq218 (X0 : G) : (sKf3 ◇ (X0 ◇ sKf3)) = (sKf3 ◇ ((X0 ◇ sKf3) ◇ sKf3)) := superpose eq213 eq85 -- superposition 85,213
  have eq233 (X0 : G) : (X0 ◇ sKf3) = (sKf3 ◇ (((sKf3 ◇ X0) ◇ sKf3) ◇ sKf3)) := superpose eq85 eq100 -- superposition 100,85
  have eq237 (X0 : G) : (X0 ◇ sKf3) = (sKf3 ◇ ((sKf3 ◇ ((X0 ◇ sKf3) ◇ sKf3)) ◇ sKf3)) := superpose eq213 eq100 -- superposition 100,213
  have eq266 (X0 : G) : (X0 ◇ sKf3) = ((X0 ◇ sKf3) ◇ sKf3) := superpose eq85 eq237 -- forward demodulation 237,85
  have eq270 (X0 : G) : (sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) = (X0 ◇ sKf3) := superpose eq218 eq233 -- forward demodulation 233,218
  have eq278 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq85 eq270 -- forward demodulation 270,85
  have eq293 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ (X2 ◇ sKf3)))) = X0 := superpose eq278 eq6 -- superposition 6,278
  have eq299 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq278 eq85 -- superposition 85,278
  have eq319 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X2))) = X0 := superpose eq278 eq293 -- forward demodulation 293,278
  have eq325 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((sKf3 ◇ X2) ◇ (X0 ◇ X2))) = X0 := superpose eq67 eq319 -- forward demodulation 319,67
  have eq328 (X0 X2 : G) : (sKf3 ◇ ((sKf3 ◇ X2) ◇ (X0 ◇ X2))) = X0 := superpose eq67 eq325 -- forward demodulation 325,67
  have eq362 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ ((X2 ◇ (sKf3 ◇ X0)) ◇ X0))) = X2 := superpose eq299 eq6 -- superposition 6,299
  have eq365 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((sKf3 ◇ sKf3) ◇ ((X2 ◇ (sKf3 ◇ X0)) ◇ X0))) = X2 := superpose eq266 eq362 -- forward demodulation 362,266
  have eq379 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (sKf3 ◇ ((X2 ◇ (sKf3 ◇ X0)) ◇ X0))) = X2 := superpose eq67 eq365 -- forward demodulation 365,67
  have eq381 (X0 X2 : G) : (sKf3 ◇ (sKf3 ◇ ((X2 ◇ (sKf3 ◇ X0)) ◇ X0))) = X2 := superpose eq67 eq379 -- forward demodulation 379,67
  have eq382 (X0 X2 : G) : ((X2 ◇ (sKf3 ◇ X0)) ◇ X0) = X2 := superpose eq299 eq381 -- forward demodulation 381,299
  have eq457 (X0 X1 : G) : ((X1 ◇ X1) ◇ (((sKf6 ◇ sKf6) ◇ sKf6) ◇ X0)) = ((X0 ◇ sKf8) ◇ sKf9) := superpose eq46 eq6 -- superposition 6,46
  have eq464 (X0 : G) : ((X0 ◇ sK1) ◇ sKf3) = ((X0 ◇ sKf8) ◇ sKf9) := superpose eq50 eq457 -- forward demodulation 457,50
  have eq469 (X0 : G) : (X0 ◇ sK1) = ((X0 ◇ sKf8) ◇ sKf9) := superpose eq278 eq464 -- forward demodulation 464,278
  have eq480 : (sKf3 ◇ sKf9) = (sKf8 ◇ sK1) := superpose eq67 eq469 -- superposition 469,67
  have eq1198 (X0 X1 : G) : (X0 ◇ (sKf3 ◇ X1)) = (sKf3 ◇ ((sKf3 ◇ X1) ◇ X0)) := superpose eq382 eq328 -- superposition 328,382
  have eq2962 (X0 : G) : (sKf3 ◇ (((sKf6 ◇ sKf6) ◇ sKf6) ◇ ((X0 ◇ sK2) ◇ sKf7))) = X0 := superpose eq17 eq23 -- superposition 23,17
  have eq3028 (X0 : G) : (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ ((X0 ◇ sK2) ◇ sKf7))) = X0 := superpose eq67 eq2962 -- forward demodulation 2962,67
  have eq3245 (X0 : G) : (((X0 ◇ sK2) ◇ sKf7) ◇ (sKf3 ◇ sKf6)) = X0 := superpose eq1198 eq3028 -- forward demodulation 3028,1198
  have eq3431 (X0 : G) : (((X0 ◇ sK2) ◇ sKf7) ◇ sK1) = X0 := superpose eq132 eq3245 -- forward demodulation 3245,132
  have eq3700 : sKf4 = ((sKf5 ◇ sKf7) ◇ sK1) := superpose eq13 eq3431 -- superposition 3431,13
  have eq3728 : sKf4 = (sKf8 ◇ sK1) := superpose eq19 eq3700 -- forward demodulation 3700,19
  have eq3754 : sKf4 = (sKf3 ◇ sKf9) := superpose eq3728 eq480 -- superposition 480,3728
  have eq3803 : sKf9 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq3754 eq85 -- superposition 85,3754
  have eq3817 : sK0 = sKf9 := superpose eq94 eq3803 -- forward demodulation 3803,94
  subsumption eq3817 eq22

set_option maxHeartbeats 1500000 in
theorem Equation73180415_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73180415 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X1) ◇ (X3 ◇ X1)))) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq9 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X3) = (((((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3)))) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X0 ◇ (X5 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))))))) := superpose eq6 eq6 -- superposition 6,6
    have eq10 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3)))) ◇ (((X4 ◇ X4) ◇ (X3 ◇ X3)) ◇ ((X5 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3)))) ◇ X0))) = X5 := superpose eq6 eq6 -- superposition 6,6
    have eq34 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X1) = (((((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X1) ◇ (X3 ◇ X1))) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X1) ◇ (X3 ◇ X1)))) ◇ (((X4 ◇ X4) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0))) := superpose eq6 eq9 -- superposition 9,6
    have eq463 (X0 X1 X2 X3 X4 X5 : G) : ((((X4 ◇ X4) ◇ X5) ◇ ((((X0 ◇ X0) ◇ X2) ◇ X0) ◇ (X5 ◇ X0))) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((((X0 ◇ X0) ◇ X2) ◇ X0) ◇ (X5 ◇ X0)))) = (((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)))) ◇ (((X3 ◇ X3) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq34 eq10 -- superposition 10,34
    have eq492 (X0 X2 X4 X5 : G) : (X2 ◇ X2) = ((((X4 ◇ X4) ◇ X5) ◇ ((((X0 ◇ X0) ◇ X2) ◇ X0) ◇ (X5 ◇ X0))) ◇ (((X4 ◇ X4) ◇ X5) ◇ ((((X0 ◇ X0) ◇ X2) ◇ X0) ◇ (X5 ◇ X0)))) := superpose eq34 eq463 -- forward demodulation 463,34
    have eq769 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ X0) ◇ X3) ◇ (X2 ◇ X3))) = ((X0 ◇ X0) ◇ (((X4 ◇ X4) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X0) ◇ ((X3 ◇ X3) ◇ X0)))) := superpose eq492 eq10 -- superposition 10,492
    have eq845 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ X3) ◇ X0) ◇ X3) ◇ (X2 ◇ X3))) = X0 := superpose eq6 eq769 -- forward demodulation 769,6
    have eq1039 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X3 ◇ X3) ◇ X0) ◇ X3) ◇ (X4 ◇ X3))))) = X4 := superpose eq845 eq845 -- superposition 845,845
    have eq1337 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X0 ◇ X0)) = X3 := superpose eq845 eq1039 -- superposition 1039,845
    have eq1566 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq1337 eq1337 -- superposition 1337,1337
    have eq2022 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq1566 eq845 -- superposition 845,1566
    have eq2346 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq2022 eq7 -- superposition 7,2022
    subsumption eq2346 eq2022
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X1) ◇ (X3 ◇ X1)))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq19 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X4 ◇ X1) ◇ (X3 ◇ X1)))) = X4 := superpose eq8 eq7 -- superposition 7,8
  have eq22 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X5 ◇ X1) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ X2) ◇ (X4 ◇ X2))) ◇ X1)))) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq26 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ (X3 ◇ X1)))) = X1 := superpose eq8 eq7 -- superposition 7,8
  have eq27 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X3) = (((((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3)))) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X0 ◇ (X5 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))))))) := superpose eq7 eq7 -- superposition 7,7
  have eq32 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X0))) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq39 (X0 X1 X2 X3 X4 X5 : G) : (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ X2) ◇ (X4 ◇ X2))) = ((X1 ◇ X1) ◇ (X0 ◇ (X5 ◇ X5))) := superpose eq7 eq32 -- superposition 32,7
  have eq71 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X3 ◇ X4) ◇ ((X2 ◇ X2) ◇ X4)))) = X3 := superpose eq8 eq19 -- superposition 19,8
  have eq503 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X3 ◇ ((X0 ◇ X2) ◇ ((((X4 ◇ X4) ◇ X5) ◇ ((X3 ◇ X6) ◇ (X5 ◇ X6))) ◇ X2))) = ((X1 ◇ X1) ◇ (X0 ◇ (X7 ◇ X7))) := superpose eq22 eq32 -- superposition 32,22
  have eq646 (X0 X1 X2 X3 X4 X5 X6 : G) : (X3 ◇ (X6 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X0) ◇ (X2 ◇ X0))))) = (((((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X0) ◇ (X2 ◇ X0))) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X0) ◇ (X2 ◇ X0)))) ◇ (((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ X6)) ◇ (X0 ◇ X0))) := superpose eq27 eq26 -- superposition 26,27
  have eq674 (X0 X1 X2 X3 X5 X6 : G) : ((X5 ◇ X5) ◇ X6) = (X3 ◇ (X6 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X3 ◇ X0) ◇ (X2 ◇ X0))))) := superpose eq32 eq646 -- forward demodulation 646,32
  have eq22789 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((X4 ◇ X4) ◇ sK0) ◇ sK2) ◇ ((X0 ◇ (sK1 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))))) ◇ sK2))) := superpose eq674 eq15 -- superposition 15,674
  have eq29520 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (sK1 ◇ X0)) ◇ sK2))) := superpose eq71 eq22789 -- superposition 22789,71
  have eq29775 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((sK1 ◇ X2) ◇ (X1 ◇ X2))) ◇ sK2))) := superpose eq39 eq29520 -- superposition 29520,39
  have eq32701 (X0 X1 X2 : G) : sK0 ≠ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK0) ◇ (X2 ◇ X2))) := superpose eq503 eq29775 -- superposition 29775,503
  subsumption eq32701 eq32

set_option maxHeartbeats 1500000 in
theorem Equation73180442_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73180442 G) : Equation42323216 G := by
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
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X2) ◇ (X3 ◇ X2)))) = X0 := mod_symm (h ..)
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
  have eq23 (X0 X1 X2 : G) : (sKf3 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X0) ◇ (X1 ◇ X0)))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq35 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ sK1) ◇ ((X1 ◇ sK1) ◇ sKf3))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq44 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf6 ◇ ((X1 ◇ sK1) ◇ sKf3))) = X1 := superpose eq15 eq35 -- forward demodulation 35,15
  have eq46 (X0 : G) : (sKf3 ◇ (sKf6 ◇ ((X0 ◇ sK1) ◇ sKf3))) = X0 := superpose eq9 eq44 -- superposition 44,9
  have eq47 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ (sKf6 ◇ (sKf3 ◇ sKf3))) := superpose eq9 eq44 -- superposition 44,9
  have eq48 (X0 : G) : sKf3 = ((X0 ◇ X0) ◇ (sKf6 ◇ (sKf6 ◇ sKf3))) := superpose eq15 eq44 -- superposition 44,15
  have eq53 : sK1 = (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ sKf3))) := superpose eq9 eq46 -- superposition 46,9
  have eq54 : sKf3 = (sKf3 ◇ (sKf6 ◇ (sKf6 ◇ sKf3))) := superpose eq15 eq46 -- superposition 46,15
  have eq58 (X0 X1 : G) : sKf3 = ((X0 ◇ X0) ◇ ((((sKf6 ◇ (sKf3 ◇ sKf3)) ◇ (sKf6 ◇ (sKf3 ◇ sKf3))) ◇ X1) ◇ (sK1 ◇ (X1 ◇ (sKf6 ◇ (sKf3 ◇ sKf3)))))) := superpose eq53 eq6 -- superposition 6,53
  have eq65 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X0 ◇ X0) ◇ ((((sKf6 ◇ (sKf3 ◇ sKf3)) ◇ (sKf6 ◇ (sKf3 ◇ sKf3))) ◇ X1) ◇ (sK1 ◇ (X1 ◇ (sKf6 ◇ (sKf3 ◇ sKf3)))))) := superpose eq47 eq6 -- superposition 6,47
  have eq66 (X2 : G) : (X2 ◇ X2) = sKf3 := superpose eq58 eq65 -- forward demodulation 65,58
  have eq72 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ X2) ◇ (sKf3 ◇ (X2 ◇ X1)))) = X1 := superpose eq66 eq6 -- superposition 6,66
  have eq75 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ sKf3)) = X2 := superpose eq66 eq6 -- superposition 6,66
  have eq78 : sK1 = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq66 eq53 -- superposition 53,66
  have eq81 (X0 X2 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ X2) ◇ sKf3)) = X2 := superpose eq66 eq75 -- forward demodulation 75,66
  have eq82 (X1 X2 : G) : (sKf3 ◇ ((sKf3 ◇ X2) ◇ (sKf3 ◇ (X2 ◇ X1)))) = X1 := superpose eq66 eq72 -- forward demodulation 72,66
  have eq86 (X2 : G) : (sKf3 ◇ ((sKf3 ◇ X2) ◇ sKf3)) = X2 := superpose eq66 eq81 -- forward demodulation 81,66
  have eq94 : sK0 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq11 eq86 -- superposition 86,11
  have eq98 : (sKf6 ◇ (sKf6 ◇ sKf3)) = (sKf3 ◇ (sKf3 ◇ sKf3)) := superpose eq54 eq86 -- superposition 86,54
  have eq100 (X0 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (sKf3 ◇ (X0 ◇ sKf3)) := superpose eq86 eq86 -- superposition 86,86
  have eq107 : (sKf3 ◇ sKf3) = (sKf6 ◇ (sKf6 ◇ sKf3)) := superpose eq66 eq98 -- forward demodulation 98,66
  have eq111 : sKf3 = (sKf6 ◇ (sKf6 ◇ sKf3)) := superpose eq66 eq107 -- forward demodulation 107,66
  have eq125 (X0 X1 : G) : sKf6 = ((X0 ◇ X0) ◇ ((((sKf6 ◇ sKf3) ◇ (sKf6 ◇ sKf3)) ◇ X1) ◇ (sKf3 ◇ (X1 ◇ (sKf6 ◇ sKf3))))) := superpose eq111 eq6 -- superposition 6,111
  have eq126 (X0 X1 : G) : sKf6 = ((X0 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ (sKf3 ◇ (X1 ◇ (sKf6 ◇ sKf3))))) := superpose eq66 eq125 -- forward demodulation 125,66
  have eq128 (X1 : G) : sKf6 = (sKf3 ◇ ((sKf3 ◇ X1) ◇ (sKf3 ◇ (X1 ◇ (sKf6 ◇ sKf3))))) := superpose eq66 eq126 -- forward demodulation 126,66
  have eq130 : sKf6 = (sKf6 ◇ sKf3) := superpose eq82 eq128 -- forward demodulation 128,82
  have eq132 : sK1 = (sKf3 ◇ sKf6) := superpose eq130 eq78 -- superposition 78,130
  have eq198 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((((sKf6 ◇ (sKf6 ◇ sKf3)) ◇ (sKf6 ◇ (sKf6 ◇ sKf3))) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ (sKf6 ◇ (sKf6 ◇ sKf3))) ◇ sKf3))) = X2 := superpose eq48 eq6 -- superposition 6,48
  have eq201 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((sKf3 ◇ sKf3) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ sKf3) ◇ sKf3))) = X2 := superpose eq111 eq198 -- forward demodulation 198,111
  have eq206 (X0 X2 : G) : ((X0 ◇ X0) ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ ((X2 ◇ sKf3) ◇ sKf3))) = X2 := superpose eq66 eq201 -- forward demodulation 201,66
  have eq210 (X0 X2 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ ((X2 ◇ sKf3) ◇ sKf3))) = X2 := superpose eq100 eq206 -- forward demodulation 206,100
  have eq212 (X0 X2 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ sKf3) ◇ ((X2 ◇ sKf3) ◇ sKf3))) = X2 := superpose eq66 eq210 -- forward demodulation 210,66
  have eq214 (X0 X2 : G) : ((X0 ◇ X0) ◇ (sKf3 ◇ ((X2 ◇ sKf3) ◇ sKf3))) = X2 := superpose eq66 eq212 -- forward demodulation 212,66
  have eq216 (X2 : G) : (sKf3 ◇ (sKf3 ◇ ((X2 ◇ sKf3) ◇ sKf3))) = X2 := superpose eq66 eq214 -- forward demodulation 214,66
  have eq221 (X0 : G) : (sKf3 ◇ (X0 ◇ sKf3)) = (sKf3 ◇ ((X0 ◇ sKf3) ◇ sKf3)) := superpose eq216 eq86 -- superposition 86,216
  have eq235 (X0 : G) : (X0 ◇ sKf3) = (sKf3 ◇ (((sKf3 ◇ X0) ◇ sKf3) ◇ sKf3)) := superpose eq86 eq100 -- superposition 100,86
  have eq252 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ ((X1 ◇ sKf3) ◇ (sKf3 ◇ sKf3)))) = X1 := superpose eq100 eq6 -- superposition 6,100
  have eq253 (X0 : G) : (sKf3 ◇ X0) = (sKf3 ◇ (sKf3 ◇ ((sKf3 ◇ (X0 ◇ sKf3)) ◇ sKf3))) := superpose eq100 eq216 -- superposition 216,100
  have eq258 (X0 : G) : (sKf3 ◇ X0) = (sKf3 ◇ (X0 ◇ sKf3)) := superpose eq86 eq253 -- forward demodulation 253,86
  have eq259 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ sKf3) ◇ ((X1 ◇ sKf3) ◇ sKf3))) = X1 := superpose eq66 eq252 -- forward demodulation 252,66
  have eq272 (X0 : G) : (sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) = (X0 ◇ sKf3) := superpose eq221 eq235 -- forward demodulation 235,221
  have eq275 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf3 ◇ ((X1 ◇ sKf3) ◇ sKf3))) = X1 := superpose eq66 eq259 -- forward demodulation 259,66
  have eq280 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq86 eq272 -- forward demodulation 272,86
  have eq283 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf3 ◇ (X1 ◇ sKf3))) = X1 := superpose eq221 eq275 -- forward demodulation 275,221
  have eq287 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf3 ◇ X1)) = X1 := superpose eq258 eq283 -- forward demodulation 283,258
  have eq288 (X1 : G) : (sKf3 ◇ (sKf3 ◇ X1)) = X1 := superpose eq66 eq287 -- forward demodulation 287,66
  have eq297 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((sKf3 ◇ sKf3) ◇ X2) ◇ (X0 ◇ (X2 ◇ sKf3)))) = X0 := superpose eq280 eq6 -- superposition 6,280
  have eq310 : sK0 = (sKf3 ◇ sKf4) := superpose eq280 eq94 -- superposition 94,280
  have eq322 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((sKf3 ◇ sKf3) ◇ X2) ◇ (X0 ◇ X2))) = X0 := superpose eq280 eq297 -- forward demodulation 297,280
  have eq328 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((sKf3 ◇ X2) ◇ (X0 ◇ X2))) = X0 := superpose eq66 eq322 -- forward demodulation 322,66
  have eq331 (X0 X2 : G) : (sKf3 ◇ ((sKf3 ◇ X2) ◇ (X0 ◇ X2))) = X0 := superpose eq66 eq328 -- forward demodulation 328,66
  have eq366 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ ((X2 ◇ (sKf3 ◇ X0)) ◇ X0))) = X2 := superpose eq288 eq6 -- superposition 6,288
  have eq369 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ ((X2 ◇ (sKf3 ◇ X0)) ◇ X0))) = X2 := superpose eq280 eq366 -- forward demodulation 366,280
  have eq383 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (sKf3 ◇ ((X2 ◇ (sKf3 ◇ X0)) ◇ X0))) = X2 := superpose eq66 eq369 -- forward demodulation 369,66
  have eq385 (X0 X2 : G) : (sKf3 ◇ (sKf3 ◇ ((X2 ◇ (sKf3 ◇ X0)) ◇ X0))) = X2 := superpose eq66 eq383 -- forward demodulation 383,66
  have eq386 (X0 X2 : G) : ((X2 ◇ (sKf3 ◇ X0)) ◇ X0) = X2 := superpose eq288 eq385 -- forward demodulation 385,288
  have eq627 (X0 X1 : G) : ((X1 ◇ X0) ◇ (sKf3 ◇ X0)) = X1 := superpose eq288 eq386 -- superposition 386,288
  have eq1979 (X0 X1 : G) : (sKf3 ◇ (X0 ◇ (X1 ◇ (sKf3 ◇ X0)))) = X1 := superpose eq288 eq331 -- superposition 331,288
  have eq3466 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ X0)) := superpose eq627 eq1979 -- superposition 1979,627
  have eq7439 (X0 : G) : (sKf3 ◇ (((sK2 ◇ sK2) ◇ sKf6) ◇ ((X0 ◇ sK2) ◇ sKf7))) = X0 := superpose eq17 eq23 -- superposition 23,17
  have eq7529 (X0 : G) : (((X0 ◇ sK2) ◇ sKf7) ◇ ((sK2 ◇ sK2) ◇ sKf6)) = X0 := superpose eq3466 eq7439 -- forward demodulation 7439,3466
  have eq7855 (X0 : G) : (((X0 ◇ sK2) ◇ sKf7) ◇ (sKf3 ◇ sKf6)) = X0 := superpose eq66 eq7529 -- forward demodulation 7529,66
  have eq8154 (X0 : G) : (((X0 ◇ sK2) ◇ sKf7) ◇ sK1) = X0 := superpose eq132 eq7855 -- forward demodulation 7855,132
  have eq8622 : sKf4 = ((sKf5 ◇ sKf7) ◇ sK1) := superpose eq13 eq8154 -- superposition 8154,13
  have eq8671 : sKf4 = (sKf8 ◇ sK1) := superpose eq19 eq8622 -- forward demodulation 8622,19
  have eq8727 : (sK1 ◇ sKf8) = (sKf3 ◇ sKf4) := superpose eq8671 eq3466 -- superposition 3466,8671
  have eq8728 : sK0 = (sK1 ◇ sKf8) := superpose eq310 eq8727 -- forward demodulation 8727,310
  have eq8815 : sK0 = sKf9 := superpose eq8728 eq21 -- superposition 21,8728
  subsumption eq8815 eq22

set_option maxHeartbeats 1500000 in
theorem Equation73298835_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73298835 G) : Equation42323216 G := by
  have h11 : Equation11 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    let sKf2 : G := (sK1 ◇ sK1)
    let sKf3 : G := (sK0 ◇ sKf2)
    have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X2))) = X0 := mod_symm (h ..)
    have eq7 : sK0 ≠ (sK0 ◇ (sK1 ◇ sK1)) := mod_symm nh
    have eq8 : sKf2 = (sK1 ◇ sK1) := rfl -- local definition 8
    have eq9 : (sK1 ◇ sK1) = sKf2 := mod_symm (eq8 ..) -- reorient equations 8
    have eq10 : sKf3 = (sK0 ◇ sKf2) := rfl -- local definition 10
    have eq11 : (sK0 ◇ sKf2) = sKf3 := mod_symm (eq10 ..) -- reorient equations 10
    have eq12 : sK0 ≠ sKf3 := mod_symm eq7 -- definition folding 7,11,9
    have eq18 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((sKf2 ◇ sK1) ◇ ((X1 ◇ sKf2) ◇ sK1))) = X1 := superpose eq9 eq6 -- superposition 6,9
    have eq23 (X0 : G) : (sKf2 ◇ ((sKf2 ◇ sK1) ◇ ((X0 ◇ sKf2) ◇ sK1))) = X0 := superpose eq9 eq18 -- superposition 18,9
    have eq24 (X0 : G) : sK0 = ((X0 ◇ X0) ◇ ((sKf2 ◇ sK1) ◇ (sKf3 ◇ sK1))) := superpose eq11 eq18 -- superposition 18,11
    have eq30 : sK0 = (sKf2 ◇ ((sKf2 ◇ sK1) ◇ (sKf3 ◇ sK1))) := superpose eq11 eq23 -- superposition 23,11
    have eq34 (X0 : G) : sKf2 = ((X0 ◇ X0) ◇ ((((sKf3 ◇ sK1) ◇ (sKf2 ◇ sK1)) ◇ (sKf3 ◇ sK1)) ◇ (sK0 ◇ (sKf3 ◇ sK1)))) := superpose eq30 eq6 -- superposition 6,30
    have eq41 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ ((((sKf3 ◇ sK1) ◇ (sKf2 ◇ sK1)) ◇ (sKf3 ◇ sK1)) ◇ (sK0 ◇ (sKf3 ◇ sK1)))) := superpose eq24 eq6 -- superposition 6,24
    have eq44 (X1 : G) : (X1 ◇ X1) = sKf2 := superpose eq34 eq41 -- forward demodulation 41,34
    have eq49 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((sKf2 ◇ X1) ◇ ((X2 ◇ sKf2) ◇ X1))) = X2 := superpose eq44 eq6 -- superposition 6,44
    have eq50 (X0 X1 X2 : G) : (X2 ◇ X1) = ((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ X1) ◇ (sKf2 ◇ X1))) := superpose eq44 eq6 -- superposition 6,44
    have eq55 (X1 X2 : G) : (X2 ◇ X1) = (sKf2 ◇ (((X1 ◇ X2) ◇ X1) ◇ (sKf2 ◇ X1))) := superpose eq44 eq50 -- forward demodulation 50,44
    have eq56 (X1 X2 : G) : (sKf2 ◇ ((sKf2 ◇ X1) ◇ ((X2 ◇ sKf2) ◇ X1))) = X2 := superpose eq44 eq49 -- forward demodulation 49,44
    have eq64 (X0 : G) : sK0 = (sKf2 ◇ ((sKf2 ◇ X0) ◇ (sKf3 ◇ X0))) := superpose eq11 eq56 -- superposition 56,11
    have eq68 (X0 : G) : (sKf2 ◇ ((sKf2 ◇ (X0 ◇ sKf2)) ◇ sKf2)) = X0 := superpose eq44 eq56 -- superposition 56,44
    have eq108 : sK0 = (sKf2 ◇ ((sKf2 ◇ sKf3) ◇ sKf2)) := superpose eq44 eq64 -- superposition 64,44
    have eq119 (X0 : G) : sKf2 = ((X0 ◇ X0) ◇ (((sKf2 ◇ (sKf2 ◇ sKf3)) ◇ sKf2) ◇ (sK0 ◇ sKf2))) := superpose eq108 eq6 -- superposition 6,108
    have eq124 (X0 : G) : sKf2 = ((X0 ◇ X0) ◇ (((sKf2 ◇ (sKf2 ◇ sKf3)) ◇ sKf2) ◇ sKf3)) := superpose eq11 eq119 -- forward demodulation 119,11
    have eq126 : sKf2 = (sKf2 ◇ (((sKf2 ◇ (sKf2 ◇ sKf3)) ◇ sKf2) ◇ sKf3)) := superpose eq44 eq124 -- forward demodulation 124,44
    have eq160 (X0 : G) : sKf2 = ((X0 ◇ X0) ◇ (((sKf3 ◇ ((sKf2 ◇ (sKf2 ◇ sKf3)) ◇ sKf2)) ◇ sKf3) ◇ (sKf2 ◇ sKf3))) := superpose eq126 eq6 -- superposition 6,126
    have eq165 : sKf2 = (sKf2 ◇ (((sKf3 ◇ ((sKf2 ◇ (sKf2 ◇ sKf3)) ◇ sKf2)) ◇ sKf3) ◇ (sKf2 ◇ sKf3))) := superpose eq44 eq160 -- forward demodulation 160,44
    have eq167 : sKf2 = (((sKf2 ◇ (sKf2 ◇ sKf3)) ◇ sKf2) ◇ sKf3) := superpose eq55 eq165 -- forward demodulation 165,55
    have eq169 : (sKf2 ◇ ((sKf2 ◇ sKf3) ◇ sKf2)) = (sKf2 ◇ (sKf2 ◇ sKf3)) := superpose eq167 eq56 -- superposition 56,167
    have eq174 : sK0 = (sKf2 ◇ (sKf2 ◇ sKf3)) := superpose eq108 eq169 -- forward demodulation 169,108
    have eq271 : ((sKf2 ◇ sKf3) ◇ sKf2) = (sKf2 ◇ ((sK0 ◇ sKf2) ◇ (sKf2 ◇ sKf2))) := superpose eq174 eq55 -- superposition 55,174
    have eq307 : (sKf2 ◇ ((sK0 ◇ sKf2) ◇ sKf2)) = ((sKf2 ◇ sKf3) ◇ sKf2) := superpose eq44 eq271 -- forward demodulation 271,44
    have eq334 : (sKf2 ◇ (sKf3 ◇ sKf2)) = ((sKf2 ◇ sKf3) ◇ sKf2) := superpose eq11 eq307 -- forward demodulation 307,11
    have eq358 : (sKf3 ◇ sKf2) = (sKf2 ◇ ((sKf2 ◇ (sKf3 ◇ sKf2)) ◇ (sKf2 ◇ sKf2))) := superpose eq334 eq55 -- superposition 55,334
    have eq375 : (sKf3 ◇ sKf2) = (sKf2 ◇ ((sKf2 ◇ (sKf3 ◇ sKf2)) ◇ sKf2)) := superpose eq44 eq358 -- forward demodulation 358,44
    have eq378 : sKf3 = (sKf3 ◇ sKf2) := superpose eq68 eq375 -- forward demodulation 375,68
    have eq392 (X0 : G) : sKf3 = ((X0 ◇ X0) ◇ ((sKf2 ◇ sK1) ◇ (sKf3 ◇ sK1))) := superpose eq378 eq18 -- superposition 18,378
    have eq399 : sK0 = sKf3 := superpose eq24 eq392 -- forward demodulation 392,24
    subsumption eq399 eq12
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X2))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := mod_symm (h11 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq12 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X3 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0))) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq14 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X4 ◇ ((((X2 ◇ X3) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X2)) ◇ (((X2 ◇ X3) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X2)))) ◇ (((X2 ◇ X3) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X2))))) = X4 := superpose eq7 eq7 -- superposition 7,7
  have eq17 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((((((X2 ◇ X3) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X2)) ◇ (X4 ◇ X4)) ◇ (((X2 ◇ X3) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X2))) ◇ ((X5 ◇ X0) ◇ (((X2 ◇ X3) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X2))))) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq18 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X2))) = X0 := superpose eq8 eq7 -- superposition 7,8
  have eq21 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ ((((X2 ◇ X2) ◇ X1) ◇ (X2 ◇ X2)) ◇ (X0 ◇ (X1 ◇ (X2 ◇ X2))))) = X0 := superpose eq8 eq7 -- superposition 7,8
  have eq22 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ ((((X2 ◇ X2) ◇ X1) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X1))) = X0 := superpose eq8 eq21 -- forward demodulation 21,8
  have eq23 (X0 X1 X2 X3 X5 : G) : ((X1 ◇ X1) ◇ (((((X2 ◇ X3) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X2)) ◇ (((X2 ◇ X3) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X2))) ◇ ((X5 ◇ X0) ◇ (((X2 ◇ X3) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X2))))) = X5 := superpose eq8 eq17 -- forward demodulation 17,8
  have eq26 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X0 ◇ (X4 ◇ (((X2 ◇ X3) ◇ X2) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X2))))) = X4 := superpose eq8 eq14 -- forward demodulation 14,8
  have eq28 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ X1))) = X0 := superpose eq8 eq22 -- forward demodulation 22,8
  have eq40 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ X0)) = X0 := superpose eq8 eq18 -- superposition 18,8
  have eq43 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq8 eq18 -- superposition 18,8
  have eq49 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq18 eq8 -- superposition 8,18
  have eq60 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0)) = X0 := superpose eq8 eq40 -- forward demodulation 40,8
  have eq62 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq8 eq60 -- forward demodulation 60,8
  have eq86 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq49 eq9 -- superposition 9,49
  have eq127 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ X2) ◇ X0) := superpose eq28 eq28 -- superposition 28,28
  have eq148 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((((((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X3)) ◇ (X4 ◇ X4)) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X3))) ◇ ((X5 ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X3))))) = X5 := superpose eq28 eq7 -- superposition 7,28
  have eq151 (X0 X1 X2 X3 X5 : G) : ((X1 ◇ X1) ◇ (((((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X3)) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X3))) ◇ ((X5 ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X3))))) = X5 := superpose eq8 eq148 -- forward demodulation 148,8
  have eq166 (X0 X2 X3 X5 : G) : ((X5 ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X3))) = X5 := superpose eq62 eq151 -- forward demodulation 151,62
  have eq186 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X3 ◇ ((X4 ◇ X4) ◇ X2)) ◇ X2))) = X3 := superpose eq49 eq12 -- superposition 12,49
  have eq219 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ (X2 ◇ X2)) ◇ ((X5 ◇ (((X3 ◇ X3) ◇ ((X0 ◇ ((X4 ◇ X4) ◇ X3)) ◇ X3)) ◇ (X2 ◇ X2))) ◇ (X2 ◇ X2)))) = X5 := superpose eq12 eq7 -- superposition 7,12
  have eq220 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ (X2 ◇ X2)) ◇ (X5 ◇ (((X3 ◇ X3) ◇ ((X0 ◇ ((X4 ◇ X4) ◇ X3)) ◇ X3)) ◇ (X2 ◇ X2))))) = X5 := superpose eq8 eq219 -- forward demodulation 219,8
  have eq242 (X2 X3 X4 : G) : ((X3 ◇ ((X4 ◇ X4) ◇ X2)) ◇ X2) = X3 := superpose eq62 eq186 -- forward demodulation 186,62
  have eq247 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ (X2 ◇ X2)) ◇ (X5 ◇ ((X3 ◇ X3) ◇ ((X0 ◇ ((X4 ◇ X4) ◇ X3)) ◇ X3))))) = X5 := superpose eq8 eq220 -- forward demodulation 220,8
  have eq256 (X0 X1 X2 X3 X5 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ (X2 ◇ X2)) ◇ (X5 ◇ ((X3 ◇ X3) ◇ X0)))) = X5 := superpose eq242 eq247 -- forward demodulation 247,242
  have eq257 (X0 X1 X3 X5 : G) : ((X1 ◇ X1) ◇ (X0 ◇ (X5 ◇ ((X3 ◇ X3) ◇ X0)))) = X5 := superpose eq8 eq256 -- forward demodulation 256,8
  have eq270 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X0) = (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X3)) := superpose eq28 eq43 -- superposition 43,28
  have eq366 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ (X0 ◇ (((X3 ◇ X4) ◇ X3) ◇ ((X2 ◇ (X4 ◇ X3)) ◇ X3)))) ◇ (X2 ◇ (X0 ◇ (((X3 ◇ X4) ◇ X3) ◇ ((X2 ◇ (X4 ◇ X3)) ◇ X3))))) ◇ ((X5 ◇ X0) ◇ (X2 ◇ (X0 ◇ (((X3 ◇ X4) ◇ X3) ◇ ((X2 ◇ (X4 ◇ X3)) ◇ X3))))))) = X5 := superpose eq26 eq12 -- superposition 12,26
  have eq379 (X0 X2 X3 X4 X5 : G) : ((X5 ◇ X0) ◇ (X2 ◇ (X0 ◇ (((X3 ◇ X4) ◇ X3) ◇ ((X2 ◇ (X4 ◇ X3)) ◇ X3))))) = X5 := superpose eq62 eq366 -- forward demodulation 366,62
  have eq497 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) ◇ ((X3 ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)))) = X3 := superpose eq62 eq12 -- superposition 12,62
  have eq536 (X0 X2 X3 : G) : ((X3 ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)) = X3 := superpose eq62 eq497 -- forward demodulation 497,62
  have eq1047 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq127 eq86 -- superposition 86,127
  have eq1667 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X2) ◇ (((((X1 ◇ X3) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X1 ◇ X3) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X4 ◇ (X3 ◇ X1)) ◇ (((X1 ◇ X3) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))))) = X4 := superpose eq127 eq23 -- superposition 23,127
  have eq1741 (X0 X1 X3 X4 : G) : ((X4 ◇ (X3 ◇ X1)) ◇ (((X1 ◇ X3) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) = X4 := superpose eq62 eq1667 -- forward demodulation 1667,62
  have eq1857 (X1 X3 X4 : G) : ((X4 ◇ (X3 ◇ X1)) ◇ (X1 ◇ X3)) = X4 := superpose eq536 eq1741 -- forward demodulation 1741,536
  have eq3331 (X0 X1 X3 X4 : G) : ((X1 ◇ X1) ◇ X0) = (X3 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X3))) := superpose eq257 eq62 -- superposition 62,257
  have eq3659 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ X2)) = (X0 ◇ ((X3 ◇ X3) ◇ (X2 ◇ X1))) := superpose eq1857 eq536 -- superposition 536,1857
  have eq10647 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ (((X0 ◇ ((X3 ◇ X4) ◇ X3)) ◇ (X4 ◇ X3)) ◇ X3))) ◇ X0) = X1 := superpose eq166 eq379 -- superposition 379,166
  have eq10771 (X0 X1 X3 X4 : G) : ((X1 ◇ (X3 ◇ ((X0 ◇ ((X3 ◇ X4) ◇ X3)) ◇ (X4 ◇ X3)))) ◇ X0) = X1 := superpose eq3659 eq10647 -- forward demodulation 10647,3659
  have eq13429 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ (sK0 ◇ X1)) ◇ sK2) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq270 eq1047 -- superposition 1047,270
  have eq15330 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X1) ◇ (sK0 ◇ (X1 ◇ X0))) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq1857 eq13429 -- superposition 13429,1857
  have eq92265 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ sK0) ◇ (sK2 ◇ ((sK0 ◇ X0) ◇ sK0))) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq10771 eq15330 -- superposition 15330,10771
  have eq92327 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ ((X2 ◇ X2) ◇ sK0)) ◇ sK0) ◇ (sK2 ◇ (((X0 ◇ X0) ◇ X1) ◇ sK0))) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq3331 eq92265 -- superposition 92265,3331
  have eq92395 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((X1 ◇ (sK2 ◇ (((X0 ◇ X0) ◇ X1) ◇ sK0))) ◇ (((X3 ◇ X3) ◇ sK1) ◇ sK2))) := superpose eq242 eq92327 -- forward demodulation 92327,242
  have eq93054 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X1 ◇ X0) ◇ (sK2 ◇ ((X0 ◇ X1) ◇ sK0))) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq1857 eq92395 -- superposition 92395,1857
  have eq93460 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ sK0) ◇ X0) ◇ (sK2 ◇ X0)) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq242 eq93054 -- superposition 93054,242
  have eq93791 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq1857 eq93460 -- superposition 93460,1857
  have eq93912 (X0 X1 : G) : sK0 ≠ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ sK0)) := superpose eq3331 eq93791 -- superposition 93791,3331
  subsumption eq93912 eq62

set_option maxHeartbeats 1500000 in
theorem Equation73300470_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73300470 G) : Equation42323216 G := by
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
  have eq6 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X4) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X4))) = X0 := mod_symm (h ..)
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
  have eq23 (X0 X1 X2 X3 : G) : (sKf3 ◇ (((X0 ◇ X1) ◇ X2) ◇ ((X3 ◇ (X1 ◇ X0)) ◇ X2))) = X3 := superpose eq9 eq6 -- superposition 6,9
  have eq27 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((sKf4 ◇ X1) ◇ ((X2 ◇ (sK0 ◇ sKf3)) ◇ X1))) = X2 := superpose eq11 eq6 -- superposition 6,11
  have eq34 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ ((X2 ◇ sKf3) ◇ X1))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq43 (X0 X1 : G) : (sKf3 ◇ ((sKf3 ◇ X0) ◇ ((X1 ◇ sKf3) ◇ X0))) = X1 := superpose eq9 eq34 -- superposition 34,9
  have eq46 (X0 X1 X2 X3 X4 : G) : sKf3 = ((X1 ◇ X1) ◇ ((sKf3 ◇ (((X2 ◇ X3) ◇ X4) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X4))) ◇ X0)) := superpose eq6 eq34 -- superposition 34,6
  have eq53 (X0 X1 : G) : sKf3 = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq23 eq46 -- forward demodulation 46,23
  have eq57 (X0 : G) : sKf3 = ((X0 ◇ X0) ◇ sKf3) := superpose eq9 eq53 -- superposition 53,9
  have eq90 (X0 X1 X2 : G) : (X2 ◇ X1) = ((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ sKf3) ◇ sKf3)) := superpose eq57 eq6 -- superposition 6,57
  have eq91 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X0 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ (sKf3 ◇ X1))) := superpose eq57 eq34 -- superposition 34,57
  have eq96 (X2 : G) : sKf3 = (X2 ◇ X2) := superpose eq53 eq91 -- forward demodulation 91,53
  have eq108 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((sKf3 ◇ (X1 ◇ sKf3)) ◇ sKf3)) = X1 := superpose eq96 eq34 -- superposition 34,96
  have eq114 (X1 : G) : (sKf3 ◇ ((sKf3 ◇ (X1 ◇ sKf3)) ◇ sKf3)) = X1 := superpose eq96 eq108 -- forward demodulation 108,96
  have eq135 (X0 : G) : (sKf3 ◇ (sKf4 ◇ ((X0 ◇ sKf3) ◇ sK0))) = X0 := superpose eq11 eq43 -- superposition 43,11
  have eq136 (X0 : G) : (sKf3 ◇ (sKf6 ◇ ((X0 ◇ sKf3) ◇ sK1))) = X0 := superpose eq15 eq43 -- superposition 43,15
  have eq138 (X0 : G) : (sKf3 ◇ (sKf3 ◇ ((X0 ◇ sKf3) ◇ sKf3))) = X0 := superpose eq96 eq43 -- superposition 43,96
  have eq530 (X0 : G) : (sKf8 ◇ sK1) = ((X0 ◇ X0) ◇ ((sKf9 ◇ sKf3) ◇ sKf3)) := superpose eq21 eq90 -- superposition 90,21
  have eq534 (X0 X1 : G) : ((sKf3 ◇ ((X0 ◇ sKf3) ◇ sKf3)) ◇ sKf3) = ((X1 ◇ X1) ◇ ((X0 ◇ sKf3) ◇ sKf3)) := superpose eq138 eq90 -- superposition 90,138
  have eq537 (X0 : G) : (sK0 ◇ sKf3) = ((X0 ◇ X0) ◇ ((sKf4 ◇ sKf3) ◇ sKf3)) := superpose eq11 eq90 -- superposition 90,11
  have eq541 (X0 : G) : (sKf7 ◇ sKf5) = ((X0 ◇ X0) ◇ ((sKf8 ◇ sKf3) ◇ sKf3)) := superpose eq19 eq90 -- superposition 90,19
  have eq549 (X0 X1 : G) : (X1 ◇ X0) = (sKf3 ◇ (X0 ◇ X1)) := superpose eq90 eq43 -- superposition 43,90
  have eq565 : (sKf7 ◇ sKf5) = (sKf3 ◇ ((sKf8 ◇ sKf3) ◇ sKf3)) := superpose eq96 eq541 -- forward demodulation 541,96
  have eq569 : (sK0 ◇ sKf3) = (sKf3 ◇ ((sKf4 ◇ sKf3) ◇ sKf3)) := superpose eq96 eq537 -- forward demodulation 537,96
  have eq572 (X0 : G) : (sKf3 ◇ ((X0 ◇ sKf3) ◇ sKf3)) = ((sKf3 ◇ ((X0 ◇ sKf3) ◇ sKf3)) ◇ sKf3) := superpose eq96 eq534 -- forward demodulation 534,96
  have eq576 : (sKf8 ◇ sK1) = (sKf3 ◇ ((sKf9 ◇ sKf3) ◇ sKf3)) := superpose eq96 eq530 -- forward demodulation 530,96
  have eq604 : (sKf7 ◇ sKf5) = (sKf3 ◇ (sKf8 ◇ sKf3)) := superpose eq549 eq565 -- forward demodulation 565,549
  have eq607 : (sK0 ◇ sKf3) = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq549 eq569 -- forward demodulation 569,549
  have eq610 (X0 : G) : (sKf3 ◇ (X0 ◇ sKf3)) = ((sKf3 ◇ (X0 ◇ sKf3)) ◇ sKf3) := superpose eq549 eq572 -- forward demodulation 572,549
  have eq614 : (sKf8 ◇ sK1) = (sKf3 ◇ (sKf9 ◇ sKf3)) := superpose eq549 eq576 -- forward demodulation 576,549
  have eq639 : (sKf7 ◇ sKf5) = (sKf3 ◇ sKf8) := superpose eq549 eq604 -- forward demodulation 604,549
  have eq642 : (sK0 ◇ sKf3) = (sKf3 ◇ sKf4) := superpose eq549 eq607 -- forward demodulation 607,549
  have eq645 (X0 : G) : (sKf3 ◇ X0) = ((sKf3 ◇ X0) ◇ sKf3) := superpose eq549 eq610 -- forward demodulation 610,549
  have eq648 : (sKf8 ◇ sK1) = (sKf3 ◇ sKf9) := superpose eq549 eq614 -- forward demodulation 614,549
  have eq725 (X0 : G) : (sKf5 ◇ sKf7) = ((X0 ◇ X0) ◇ (((sKf3 ◇ sKf8) ◇ sKf3) ◇ sKf3)) := superpose eq639 eq90 -- superposition 90,639
  have eq730 : (sKf5 ◇ sKf7) = (sKf8 ◇ sKf3) := superpose eq90 eq725 -- forward demodulation 725,90
  have eq733 : sKf8 = (sKf8 ◇ sKf3) := superpose eq19 eq730 -- forward demodulation 730,19
  have eq744 : sKf8 = (sKf3 ◇ (sKf6 ◇ (sKf8 ◇ sK1))) := superpose eq733 eq136 -- superposition 136,733
  have eq753 : sKf8 = ((sKf8 ◇ sK1) ◇ sKf6) := superpose eq549 eq744 -- forward demodulation 744,549
  have eq766 : sKf8 = ((sKf3 ◇ sKf9) ◇ sKf6) := superpose eq648 eq753 -- forward demodulation 753,648
  have eq872 (X0 X1 : G) : (sKf3 ◇ (sKf3 ◇ ((X1 ◇ (X0 ◇ X0)) ◇ sKf3))) = X1 := superpose eq57 eq23 -- superposition 23,57
  have eq1002 (X0 X1 : G) : (((X1 ◇ (X0 ◇ X0)) ◇ sKf3) ◇ sKf3) = X1 := superpose eq549 eq872 -- forward demodulation 872,549
  have eq1080 (X1 : G) : (((X1 ◇ sKf3) ◇ sKf3) ◇ sKf3) = X1 := superpose eq96 eq1002 -- forward demodulation 1002,96
  have eq1263 : sK0 = (sKf3 ◇ (sKf4 ◇ ((sKf3 ◇ sKf4) ◇ sK0))) := superpose eq642 eq135 -- superposition 135,642
  have eq1265 : sK0 = (sKf3 ◇ (sKf3 ◇ ((sKf3 ◇ sKf4) ◇ sKf3))) := superpose eq642 eq138 -- superposition 138,642
  have eq1268 (X0 : G) : (sKf3 ◇ sK0) = ((X0 ◇ X0) ◇ (((sKf3 ◇ sKf4) ◇ sKf3) ◇ sKf3)) := superpose eq642 eq90 -- superposition 90,642
  have eq1273 : (sKf3 ◇ sK0) = (sKf4 ◇ sKf3) := superpose eq90 eq1268 -- forward demodulation 1268,90
  have eq1276 : sK0 = (((sKf3 ◇ sKf4) ◇ sKf3) ◇ sKf3) := superpose eq549 eq1265 -- forward demodulation 1265,549
  have eq1278 : sK0 = (((sKf3 ◇ sKf4) ◇ sK0) ◇ sKf4) := superpose eq549 eq1263 -- forward demodulation 1263,549
  have eq1288 : sKf4 = (sKf4 ◇ sKf3) := superpose eq11 eq1273 -- forward demodulation 1273,11
  have eq1291 : sK0 = ((sKf3 ◇ sKf4) ◇ sKf3) := superpose eq645 eq1276 -- forward demodulation 1276,645
  have eq1300 : sK0 = (sKf3 ◇ sKf4) := superpose eq645 eq1291 -- forward demodulation 1291,645
  have eq1308 (X0 : G) : sKf4 = (sKf3 ◇ ((sKf3 ◇ X0) ◇ (sKf4 ◇ X0))) := superpose eq1288 eq43 -- superposition 43,1288
  have eq1335 (X0 : G) : sKf4 = ((sKf4 ◇ X0) ◇ (sKf3 ◇ X0)) := superpose eq549 eq1308 -- forward demodulation 1308,549
  have eq1384 (X0 : G) : (sK1 ◇ sKf8) = ((X0 ◇ X0) ◇ (((sKf3 ◇ sKf9) ◇ sKf3) ◇ sKf3)) := superpose eq648 eq90 -- superposition 90,648
  have eq1389 : (sK1 ◇ sKf8) = (sKf9 ◇ sKf3) := superpose eq90 eq1384 -- forward demodulation 1384,90
  have eq1394 : sKf9 = (sKf9 ◇ sKf3) := superpose eq21 eq1389 -- forward demodulation 1389,21
  have eq1499 (X0 : G) : (sKf3 ◇ (sKf8 ◇ ((X0 ◇ (sKf9 ◇ sKf3)) ◇ sKf6))) = X0 := superpose eq766 eq23 -- superposition 23,766
  have eq1512 (X0 : G) : (((X0 ◇ (sKf9 ◇ sKf3)) ◇ sKf6) ◇ sKf8) = X0 := superpose eq549 eq1499 -- forward demodulation 1499,549
  have eq1517 (X0 : G) : (((X0 ◇ sKf9) ◇ sKf6) ◇ sKf8) = X0 := superpose eq1394 eq1512 -- forward demodulation 1512,1394
  have eq1751 (X0 : G) : ((X0 ◇ sKf3) ◇ sKf3) = (sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) := superpose eq1080 eq114 -- superposition 114,1080
  have eq1766 (X0 : G) : ((X0 ◇ sKf3) ◇ sKf3) = (sKf3 ◇ (sKf3 ◇ X0)) := superpose eq549 eq1751 -- forward demodulation 1751,549
  have eq1791 (X0 : G) : (X0 ◇ sKf3) = ((X0 ◇ sKf3) ◇ sKf3) := superpose eq549 eq1766 -- forward demodulation 1766,549
  have eq1878 (X0 : G) : (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf3))) = X0 := superpose eq549 eq138 -- superposition 138,549
  have eq1893 (X0 X1 X2 : G) : ((X1 ◇ X0) ◇ sKf3) = ((X2 ◇ X2) ◇ (((X0 ◇ X1) ◇ sKf3) ◇ sKf3)) := superpose eq549 eq90 -- superposition 90,549
  have eq1898 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ sKf3) := superpose eq90 eq1893 -- forward demodulation 1893,90
  have eq1908 (X0 : G) : ((X0 ◇ sKf3) ◇ sKf3) = X0 := superpose eq549 eq1878 -- forward demodulation 1878,549
  have eq1954 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq1898 eq1908 -- forward demodulation 1908,1898
  have eq2423 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK0 ◇ ((X1 ◇ (sK0 ◇ (sKf3 ◇ sKf4))) ◇ sKf4))) = X1 := superpose eq1278 eq6 -- superposition 6,1278
  have eq2436 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK0 ◇ ((X1 ◇ (sK0 ◇ sK0)) ◇ sKf4))) = X1 := superpose eq1300 eq2423 -- forward demodulation 2423,1300
  have eq2444 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK0 ◇ ((X1 ◇ sKf3) ◇ sKf4))) = X1 := superpose eq96 eq2436 -- forward demodulation 2436,96
  have eq2452 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK0 ◇ (X1 ◇ sKf4))) = X1 := superpose eq1954 eq2444 -- forward demodulation 2444,1954
  have eq2458 (X1 : G) : (sKf3 ◇ (sK0 ◇ (X1 ◇ sKf4))) = X1 := superpose eq96 eq2452 -- forward demodulation 2452,96
  have eq2461 (X1 : G) : ((X1 ◇ sKf4) ◇ sK0) = X1 := superpose eq549 eq2458 -- forward demodulation 2458,549
  have eq2749 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ sKf3) ◇ ((X2 ◇ (sKf3 ◇ X0)) ◇ sKf3))) = X2 := superpose eq1791 eq6 -- superposition 6,1791
  have eq2786 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ sKf3) ◇ (X2 ◇ (sKf3 ◇ X0)))) = X2 := superpose eq1898 eq2749 -- forward demodulation 2749,1898
  have eq2798 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X0 ◇ (X2 ◇ (sKf3 ◇ X0)))) = X2 := superpose eq1954 eq2786 -- forward demodulation 2786,1954
  have eq2804 (X0 X2 : G) : (sKf3 ◇ (X0 ◇ (X2 ◇ (sKf3 ◇ X0)))) = X2 := superpose eq96 eq2798 -- forward demodulation 2798,96
  have eq2807 (X0 X2 : G) : ((X2 ◇ (sKf3 ◇ X0)) ◇ X0) = X2 := superpose eq549 eq2804 -- forward demodulation 2804,549
  have eq3585 (X0 : G) : (sKf3 ◇ sKf4) = ((sKf3 ◇ X0) ◇ (sKf4 ◇ X0)) := superpose eq1335 eq549 -- superposition 549,1335
  have eq3587 (X0 : G) : sK0 = ((sKf3 ◇ X0) ◇ (sKf4 ◇ X0)) := superpose eq1300 eq3585 -- forward demodulation 3585,1300
  have eq4731 (X0 : G) : (X0 ◇ (sKf3 ◇ sKf9)) = ((X0 ◇ sKf6) ◇ sKf8) := superpose eq2807 eq1517 -- superposition 1517,2807
  have eq5058 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf5 ◇ ((X1 ◇ (sK0 ◇ sKf3)) ◇ sK2))) = X1 := superpose eq13 eq27 -- superposition 27,13
  have eq5174 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf5 ◇ ((X1 ◇ (sKf3 ◇ sKf4)) ◇ sK2))) = X1 := superpose eq642 eq5058 -- forward demodulation 5058,642
  have eq5238 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf5 ◇ ((X1 ◇ sK0) ◇ sK2))) = X1 := superpose eq1300 eq5174 -- forward demodulation 5174,1300
  have eq5300 (X1 : G) : (sKf3 ◇ (sKf5 ◇ ((X1 ◇ sK0) ◇ sK2))) = X1 := superpose eq96 eq5238 -- forward demodulation 5238,96
  have eq5357 (X1 : G) : (((X1 ◇ sK0) ◇ sK2) ◇ sKf5) = X1 := superpose eq549 eq5300 -- forward demodulation 5300,549
  have eq5424 (X0 : G) : (X0 ◇ sKf4) = ((X0 ◇ sK2) ◇ sKf5) := superpose eq2461 eq5357 -- superposition 5357,2461
  have eq6082 : (sKf7 ◇ sKf5) = (sKf6 ◇ sKf4) := superpose eq17 eq5424 -- superposition 5424,17
  have eq6107 : (sKf3 ◇ sKf8) = (sKf6 ◇ sKf4) := superpose eq639 eq6082 -- forward demodulation 6082,639
  have eq6129 : (sKf3 ◇ (sKf3 ◇ sKf8)) = (sKf4 ◇ sKf6) := superpose eq6107 eq549 -- superposition 549,6107
  have eq6133 : (sKf8 ◇ sKf3) = (sKf4 ◇ sKf6) := superpose eq549 eq6129 -- forward demodulation 6129,549
  have eq6142 : sKf8 = (sKf4 ◇ sKf6) := superpose eq733 eq6133 -- forward demodulation 6133,733
  have eq6155 : sK0 = ((sKf3 ◇ sKf6) ◇ sKf8) := superpose eq6142 eq3587 -- superposition 3587,6142
  have eq6175 : sK0 = (sKf3 ◇ (sKf3 ◇ sKf9)) := superpose eq4731 eq6155 -- forward demodulation 6155,4731
  have eq6184 : sK0 = (sKf9 ◇ sKf3) := superpose eq549 eq6175 -- forward demodulation 6175,549
  have eq6191 : sK0 = sKf9 := superpose eq1954 eq6184 -- forward demodulation 6184,1954
  subsumption eq6191 eq22

set_option maxHeartbeats 1500000 in
theorem Equation89176740_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation89176740 G) : Equation42323216 G := by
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
  have eq6 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X1) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ (X1 ◇ X2))) = X0 := mod_symm (h ..)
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
  have eq23 (X0 X1 : G) : ((sKf3 ◇ sK1) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X1) ◇ (sK1 ◇ X1))) = X0 := superpose eq9 eq6 -- superposition 6,9
  have eq24 (X0 X1 : G) : sK1 = (((X0 ◇ X0) ◇ X0) ◇ (((sKf3 ◇ sK1) ◇ X1) ◇ (X0 ◇ X1))) := superpose eq9 eq6 -- superposition 6,9
  have eq27 (X0 : G) : ((sKf3 ◇ sK1) ◇ ((((X0 ◇ X0) ◇ X0) ◇ sK1) ◇ sKf3)) = X0 := superpose eq9 eq6 -- superposition 6,9
  have eq28 (X0 : G) : (((sK1 ◇ sK1) ◇ sK1) ◇ ((((X0 ◇ X0) ◇ X0) ◇ sKf8) ◇ sKf9)) = X0 := superpose eq21 eq6 -- superposition 6,21
  have eq33 (X0 : G) : (((sKf6 ◇ sKf6) ◇ sKf6) ◇ ((((X0 ◇ X0) ◇ X0) ◇ sK2) ◇ sKf7)) = X0 := superpose eq17 eq6 -- superposition 6,17
  have eq34 (X0 : G) : ((sKf3 ◇ sK1) ◇ ((((X0 ◇ X0) ◇ X0) ◇ sKf8) ◇ sKf9)) = X0 := superpose eq9 eq28 -- forward demodulation 28,9
  have eq35 (X0 : G) : (sKf6 ◇ ((((X0 ◇ X0) ◇ X0) ◇ sK1) ◇ sKf3)) = X0 := superpose eq15 eq27 -- forward demodulation 27,15
  have eq36 (X0 X1 : G) : sK1 = (((X0 ◇ X0) ◇ X0) ◇ ((sKf6 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq15 eq24 -- forward demodulation 24,15
  have eq37 (X0 X1 : G) : (sKf6 ◇ ((((X0 ◇ X0) ◇ X0) ◇ X1) ◇ (sK1 ◇ X1))) = X0 := superpose eq15 eq23 -- forward demodulation 23,15
  have eq38 (X0 : G) : (sKf6 ◇ ((((X0 ◇ X0) ◇ X0) ◇ sKf8) ◇ sKf9)) = X0 := superpose eq15 eq34 -- forward demodulation 34,15
  have eq39 : sK1 = (sKf6 ◇ (((sKf3 ◇ sK1) ◇ sK1) ◇ sKf3)) := superpose eq9 eq35 -- superposition 35,9
  have eq41 : sK1 = (sKf6 ◇ ((sKf6 ◇ sK1) ◇ sKf3)) := superpose eq15 eq39 -- forward demodulation 39,15
  have eq43 : sK1 = (sKf6 ◇ (((sKf3 ◇ sK1) ◇ sKf8) ◇ sKf9)) := superpose eq9 eq38 -- superposition 38,9
  have eq45 : sK1 = (sKf6 ◇ ((sKf6 ◇ sKf8) ◇ sKf9)) := superpose eq15 eq43 -- forward demodulation 43,15
  have eq58 : sK1 = (((sKf3 ◇ sKf3) ◇ sKf3) ◇ ((sKf6 ◇ sK1) ◇ sKf6)) := superpose eq15 eq36 -- superposition 36,15
  have eq64 (X0 : G) : sK1 = (((sKf6 ◇ sKf6) ◇ sKf6) ◇ (X0 ◇ X0)) := superpose eq38 eq36 -- superposition 36,38
  have eq65 : sK1 = (((sKf6 ◇ sKf6) ◇ sKf6) ◇ (sK1 ◇ sK1)) := superpose eq45 eq36 -- superposition 36,45
  have eq68 : sK1 = (((sKf6 ◇ sKf6) ◇ sKf6) ◇ sKf3) := superpose eq9 eq65 -- forward demodulation 65,9
  have eq74 (X0 : G) : sKf6 = (((X0 ◇ X0) ◇ X0) ◇ (sK1 ◇ (X0 ◇ sKf3))) := superpose eq68 eq6 -- superposition 6,68
  have eq78 (X0 X1 : G) : sKf6 = (((X0 ◇ X0) ◇ X0) ◇ (sK1 ◇ (X0 ◇ (X1 ◇ X1)))) := superpose eq64 eq6 -- superposition 6,64
  have eq143 (X0 : G) : sKf6 = (sKf6 ◇ (sK1 ◇ (sK1 ◇ (X0 ◇ X0)))) := superpose eq64 eq37 -- superposition 37,64
  have eq149 (X0 : G) : (sKf6 ◇ (sKf6 ◇ (sK1 ◇ (sK1 ◇ (X0 ◇ sKf3))))) = X0 := superpose eq74 eq37 -- superposition 37,74
  have eq193 : ((sKf6 ◇ sKf6) ◇ sKf6) = (sKf6 ◇ (sKf6 ◇ (sK1 ◇ (sK1 ◇ sK1)))) := superpose eq68 eq149 -- superposition 149,68
  have eq194 : sKf3 = (sKf6 ◇ sKf6) := superpose eq143 eq149 -- superposition 149,143
  have eq199 : ((sKf6 ◇ sKf6) ◇ sKf6) = (sKf6 ◇ (sKf6 ◇ (sK1 ◇ sKf3))) := superpose eq9 eq193 -- forward demodulation 193,9
  have eq200 : (sKf6 ◇ (sKf6 ◇ (sK1 ◇ sKf3))) = (sKf3 ◇ sKf6) := superpose eq194 eq199 -- forward demodulation 199,194
  have eq204 (X0 : G) : sK1 = (((X0 ◇ X0) ◇ X0) ◇ (sKf3 ◇ (X0 ◇ sKf6))) := superpose eq194 eq36 -- superposition 36,194
  have eq256 (X0 : G) : (sKf6 ◇ (sK1 ◇ (sK1 ◇ (sKf3 ◇ (X0 ◇ sKf6))))) = X0 := superpose eq204 eq37 -- superposition 37,204
  have eq414 (X0 X1 : G) : (sKf6 ◇ (sKf6 ◇ (sK1 ◇ (sK1 ◇ (X0 ◇ (X1 ◇ X1)))))) = X0 := superpose eq78 eq37 -- superposition 37,78
  have eq516 (X0 : G) : (X0 ◇ X0) = (sKf6 ◇ sKf6) := superpose eq143 eq414 -- superposition 414,143
  have eq528 (X0 : G) : (X0 ◇ X0) = sKf3 := superpose eq194 eq516 -- forward demodulation 516,194
  have eq539 (X0 : G) : (sKf6 ◇ (((sKf3 ◇ X0) ◇ sK1) ◇ sKf3)) = X0 := superpose eq528 eq35 -- superposition 35,528
  have eq564 : sKf6 = ((sKf3 ◇ sKf3) ◇ (sK1 ◇ sKf3)) := superpose eq528 eq74 -- superposition 74,528
  have eq580 : sK1 = ((sKf3 ◇ sKf3) ◇ ((sKf6 ◇ sK1) ◇ sKf6)) := superpose eq528 eq58 -- superposition 58,528
  have eq592 : sK1 = (sKf3 ◇ ((sKf6 ◇ sK1) ◇ sKf6)) := superpose eq528 eq580 -- forward demodulation 580,528
  have eq597 : sKf6 = (sKf3 ◇ (sK1 ◇ sKf3)) := superpose eq528 eq564 -- forward demodulation 564,528
  have eq642 : (sKf6 ◇ sK1) = (sKf6 ◇ (sK1 ◇ (sK1 ◇ sK1))) := superpose eq592 eq256 -- superposition 256,592
  have eq650 : (sKf6 ◇ sK1) = (sKf6 ◇ (sK1 ◇ sKf3)) := superpose eq9 eq642 -- forward demodulation 642,9
  have eq700 : (sKf3 ◇ sKf6) = (sKf6 ◇ (sKf6 ◇ sK1)) := superpose eq650 eq200 -- superposition 200,650
  have eq725 : (sKf6 ◇ ((sKf6 ◇ sK1) ◇ sKf3)) = (sK1 ◇ sKf3) := superpose eq597 eq539 -- superposition 539,597
  have eq743 : sK1 = (sK1 ◇ sKf3) := superpose eq41 eq725 -- forward demodulation 725,41
  have eq755 : sK1 = (sKf6 ◇ (sKf6 ◇ (sK1 ◇ (sK1 ◇ sK1)))) := superpose eq743 eq149 -- superposition 149,743
  have eq763 : sK1 = (sKf6 ◇ (sKf6 ◇ (sK1 ◇ sKf3))) := superpose eq9 eq755 -- forward demodulation 755,9
  have eq771 : sK1 = (sKf6 ◇ (sKf6 ◇ sK1)) := superpose eq650 eq763 -- forward demodulation 763,650
  have eq808 : sK1 = (sKf3 ◇ sKf6) := superpose eq771 eq700 -- superposition 700,771
  have eq3069 (X0 : G) : (((sKf6 ◇ sKf6) ◇ sKf6) ◇ (((sKf3 ◇ X0) ◇ sK2) ◇ sKf7)) = X0 := superpose eq528 eq33 -- superposition 33,528
  have eq3084 (X0 : G) : ((sKf3 ◇ sKf6) ◇ (((sKf3 ◇ X0) ◇ sK2) ◇ sKf7)) = X0 := superpose eq194 eq3069 -- forward demodulation 3069,194
  have eq3092 (X0 : G) : (sK1 ◇ (((sKf3 ◇ X0) ◇ sK2) ◇ sKf7)) = X0 := superpose eq808 eq3084 -- forward demodulation 3084,808
  have eq3139 : sK0 = (sK1 ◇ ((sKf4 ◇ sK2) ◇ sKf7)) := superpose eq11 eq3092 -- superposition 3092,11
  have eq3158 : sK0 = (sK1 ◇ (sKf5 ◇ sKf7)) := superpose eq13 eq3139 -- forward demodulation 3139,13
  have eq3176 : sK0 = (sK1 ◇ sKf8) := superpose eq19 eq3158 -- forward demodulation 3158,19
  have eq3187 : sK0 = sKf9 := superpose eq3176 eq21 -- superposition 21,3176
  subsumption eq3187 eq22

end HNAllLaws

#print axioms HNAllLaws.Equation69581778_implies_Equation42323216
#print axioms HNAllLaws.Equation70978107_implies_Equation42323216
#print axioms HNAllLaws.Equation73169267_implies_Equation42323216
#print axioms HNAllLaws.Equation73179688_implies_Equation42323216
#print axioms HNAllLaws.Equation73180065_implies_Equation42323216
#print axioms HNAllLaws.Equation73180415_implies_Equation42323216
#print axioms HNAllLaws.Equation73180442_implies_Equation42323216
#print axioms HNAllLaws.Equation73298835_implies_Equation42323216
#print axioms HNAllLaws.Equation73300470_implies_Equation42323216
#print axioms HNAllLaws.Equation89176740_implies_Equation42323216
