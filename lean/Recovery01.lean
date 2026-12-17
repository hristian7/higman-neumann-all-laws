import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

set_option maxHeartbeats 1500000 in
theorem Equation48272890_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation48272890 G) : Equation42323216 G := by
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
  have eq7 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X1 ◇ X3) ◇ X1)) ◇ (X3 ◇ X1))) = X0 := mod_symm (h ..)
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
  have eq63 (X0 X1 X2 : G) : (X0 ◇ (((sKf3 ◇ X1) ◇ ((X0 ◇ X2) ◇ X0)) ◇ (X2 ◇ X0))) = X1 := superpose eq31 eq7 -- superposition 7,31
  have eq64 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ X0) ◇ (((X2 ◇ X2) ◇ X4) ◇ (X2 ◇ X2))) ◇ (X4 ◇ (X2 ◇ X2))) = (X1 ◇ ((X0 ◇ ((X1 ◇ X5) ◇ X1)) ◇ (X5 ◇ X1))) := superpose eq7 eq7 -- superposition 7,7
  have eq68 (X0 X1 : G) : (sKf3 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (sKf4 ◇ sKf3)) ◇ (sK0 ◇ sKf3))) = X1 := superpose eq36 eq7 -- superposition 7,36
  have eq74 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ ((((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) ◇ X2) ◇ ((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)))) ◇ X0)) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq75 (X0 X1 : G) : (sK1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (sKf3 ◇ sK1)) ◇ sKf3)) = X1 := superpose eq31 eq7 -- superposition 7,31
  have eq82 (X0 X1 : G) : (sK1 ◇ ((((X0 ◇ X0) ◇ X1) ◇ sKf6) ◇ sKf3)) = X1 := superpose eq46 eq75 -- forward demodulation 75,46
  have eq84 (X0 : G) : (sK1 ◇ (((sKf3 ◇ X0) ◇ sKf6) ◇ sKf3)) = X0 := superpose eq31 eq82 -- superposition 82,31
  have eq108 (X0 X1 : G) : sK0 = (X0 ◇ ((sKf4 ◇ ((X0 ◇ X1) ◇ X0)) ◇ (X1 ◇ X0))) := superpose eq36 eq63 -- superposition 63,36
  have eq154 (X0 X1 : G) : sK0 = (sK1 ◇ ((sKf4 ◇ (X0 ◇ sK1)) ◇ (((((X1 ◇ X1) ◇ X0) ◇ sKf6) ◇ sKf3) ◇ sK1))) := superpose eq82 eq108 -- superposition 108,82
  have eq265 (X0 X1 : G) : (sK1 ◇ ((X0 ◇ sKf6) ◇ sKf3)) = ((((X1 ◇ X1) ◇ X0) ◇ (sKf4 ◇ sKf3)) ◇ (sK0 ◇ sKf3)) := superpose eq68 eq84 -- superposition 84,68
  have eq793 (X0 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ sKf6) ◇ sKf3))) = X0 := superpose eq265 eq68 -- superposition 68,265
  have eq810 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = (sKf3 ◇ X0) := superpose eq82 eq793 -- superposition 793,82
  have eq910 (X0 : G) : (X0 ◇ X0) = (sKf3 ◇ (sK1 ◇ ((sKf3 ◇ sKf6) ◇ sKf3))) := superpose eq810 eq793 -- superposition 793,810
  have eq911 (X0 : G) : sKf3 = (X0 ◇ X0) := superpose eq793 eq910 -- forward demodulation 910,793
  have eq988 (X0 : G) : (X0 ◇ (sKf3 ◇ (X0 ◇ X0))) = X0 := superpose eq911 eq7 -- superposition 7,911
  have eq997 (X0 : G) : (X0 ◇ (sKf3 ◇ sKf3)) = X0 := superpose eq911 eq988 -- forward demodulation 988,911
  have eq1020 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq911 eq997 -- forward demodulation 997,911
  have eq2709 (X0 X1 X3 X4 X5 : G) : (X1 ◇ ((X0 ◇ ((X1 ◇ X5) ◇ X1)) ◇ (X5 ◇ X1))) = ((((X3 ◇ X3) ◇ X0) ◇ ((sKf3 ◇ X4) ◇ sKf3)) ◇ (X4 ◇ sKf3)) := superpose eq911 eq64 -- forward demodulation 64,911
  have eq2710 (X0 X1 X3 X4 X5 : G) : (X1 ◇ ((X0 ◇ ((X1 ◇ X5) ◇ X1)) ◇ (X5 ◇ X1))) = ((((X3 ◇ X3) ◇ X0) ◇ ((sKf3 ◇ X4) ◇ sKf3)) ◇ X4) := superpose eq1020 eq2709 -- forward demodulation 2709,1020
  have eq2711 (X0 X1 X3 X4 X5 : G) : (X1 ◇ ((X0 ◇ ((X1 ◇ X5) ◇ X1)) ◇ (X5 ◇ X1))) = ((((X3 ◇ X3) ◇ X0) ◇ (sKf3 ◇ X4)) ◇ X4) := superpose eq1020 eq2710 -- forward demodulation 2710,1020
  have eq2712 (X0 X1 X4 X5 : G) : (X1 ◇ ((X0 ◇ ((X1 ◇ X5) ◇ X1)) ◇ (X5 ◇ X1))) = (((sKf3 ◇ X0) ◇ (sKf3 ◇ X4)) ◇ X4) := superpose eq810 eq2711 -- forward demodulation 2711,810
  have eq2897 (X0 X3 : G) : (((sKf3 ◇ (sKf3 ◇ X0)) ◇ (sKf3 ◇ X3)) ◇ X3) = X0 := superpose eq63 eq2712 -- superposition 2712,63
  have eq3730 (X0 X2 X3 X4 X5 : G) : ((((sKf3 ◇ X0) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ (((((sKf3 ◇ X0) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) ◇ X2) ◇ (((sKf3 ◇ X0) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)))) ◇ X0)) = X5 := superpose eq810 eq74 -- forward demodulation 74,810
  have eq3731 (X0 X2 X3 X5 : G) : ((((sKf3 ◇ X0) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) ◇ (((sKf3 ◇ X5) ◇ (((((sKf3 ◇ X0) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) ◇ X2) ◇ (((sKf3 ◇ X0) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)))) ◇ X0)) = X5 := superpose eq810 eq3730 -- forward demodulation 3730,810
  have eq3895 (X0 X1 : G) : ((((sKf3 ◇ X0) ◇ (sKf4 ◇ sKf3)) ◇ (sK0 ◇ sKf3)) ◇ (((sKf3 ◇ X1) ◇ (((((sKf3 ◇ X0) ◇ (sKf4 ◇ sKf3)) ◇ (sK0 ◇ sKf3)) ◇ sKf3) ◇ (((sKf3 ◇ X0) ◇ (sKf4 ◇ sKf3)) ◇ (sK0 ◇ sKf3)))) ◇ X0)) = X1 := superpose eq36 eq3731 -- superposition 3731,36
  have eq3896 (X0 X1 : G) : ((((sKf3 ◇ X0) ◇ (sKf6 ◇ sKf3)) ◇ (sK1 ◇ sKf3)) ◇ (((sKf3 ◇ X1) ◇ (((((sKf3 ◇ X0) ◇ (sKf6 ◇ sKf3)) ◇ (sK1 ◇ sKf3)) ◇ sKf3) ◇ (((sKf3 ◇ X0) ◇ (sKf6 ◇ sKf3)) ◇ (sK1 ◇ sKf3)))) ◇ X0)) = X1 := superpose eq46 eq3731 -- superposition 3731,46
  have eq4080 (X0 X1 : G) : ((((sKf3 ◇ X0) ◇ (sKf6 ◇ sKf3)) ◇ sK1) ◇ (((sKf3 ◇ X1) ◇ (((((sKf3 ◇ X0) ◇ (sKf6 ◇ sKf3)) ◇ sK1) ◇ sKf3) ◇ (((sKf3 ◇ X0) ◇ (sKf6 ◇ sKf3)) ◇ sK1))) ◇ X0)) = X1 := superpose eq1020 eq3896 -- forward demodulation 3896,1020
  have eq4081 (X0 X1 : G) : ((((sKf3 ◇ X0) ◇ (sKf4 ◇ sKf3)) ◇ sK0) ◇ (((sKf3 ◇ X1) ◇ (((((sKf3 ◇ X0) ◇ (sKf4 ◇ sKf3)) ◇ sK0) ◇ sKf3) ◇ (((sKf3 ◇ X0) ◇ (sKf4 ◇ sKf3)) ◇ sK0))) ◇ X0)) = X1 := superpose eq1020 eq3895 -- forward demodulation 3895,1020
  have eq4183 (X0 X1 : G) : ((((sKf3 ◇ X0) ◇ sKf6) ◇ sK1) ◇ (((sKf3 ◇ X1) ◇ (((((sKf3 ◇ X0) ◇ sKf6) ◇ sK1) ◇ sKf3) ◇ (((sKf3 ◇ X0) ◇ sKf6) ◇ sK1))) ◇ X0)) = X1 := superpose eq1020 eq4080 -- forward demodulation 4080,1020
  have eq4184 (X0 X1 : G) : ((((sKf3 ◇ X0) ◇ sKf4) ◇ sK0) ◇ (((sKf3 ◇ X1) ◇ (((((sKf3 ◇ X0) ◇ sKf4) ◇ sK0) ◇ sKf3) ◇ (((sKf3 ◇ X0) ◇ sKf4) ◇ sK0))) ◇ X0)) = X1 := superpose eq1020 eq4081 -- forward demodulation 4081,1020
  have eq4265 (X0 X1 : G) : ((((sKf3 ◇ X0) ◇ sKf6) ◇ sK1) ◇ (((sKf3 ◇ X1) ◇ ((((sKf3 ◇ X0) ◇ sKf6) ◇ sK1) ◇ (((sKf3 ◇ X0) ◇ sKf6) ◇ sK1))) ◇ X0)) = X1 := superpose eq1020 eq4183 -- forward demodulation 4183,1020
  have eq4266 (X0 X1 : G) : ((((sKf3 ◇ X0) ◇ sKf4) ◇ sK0) ◇ (((sKf3 ◇ X1) ◇ ((((sKf3 ◇ X0) ◇ sKf4) ◇ sK0) ◇ (((sKf3 ◇ X0) ◇ sKf4) ◇ sK0))) ◇ X0)) = X1 := superpose eq1020 eq4184 -- forward demodulation 4184,1020
  have eq4325 (X0 X1 : G) : ((((sKf3 ◇ X0) ◇ sKf6) ◇ sK1) ◇ (((sKf3 ◇ X1) ◇ sKf3) ◇ X0)) = X1 := superpose eq911 eq4265 -- forward demodulation 4265,911
  have eq4326 (X0 X1 : G) : ((((sKf3 ◇ X0) ◇ sKf4) ◇ sK0) ◇ (((sKf3 ◇ X1) ◇ sKf3) ◇ X0)) = X1 := superpose eq911 eq4266 -- forward demodulation 4266,911
  have eq4365 (X0 X1 : G) : ((((sKf3 ◇ X0) ◇ sKf6) ◇ sK1) ◇ ((sKf3 ◇ X1) ◇ X0)) = X1 := superpose eq1020 eq4325 -- forward demodulation 4325,1020
  have eq4366 (X0 X1 : G) : ((((sKf3 ◇ X0) ◇ sKf4) ◇ sK0) ◇ ((sKf3 ◇ X1) ◇ X0)) = X1 := superpose eq1020 eq4326 -- forward demodulation 4326,1020
  have eq5088 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq810 eq2897 -- superposition 2897,810
  have eq5111 (X0 : G) : (sK1 ◇ (((sKf3 ◇ X0) ◇ sKf6) ◇ sKf3)) = ((X0 ◇ (sKf4 ◇ sKf3)) ◇ (sK0 ◇ sKf3)) := superpose eq2897 eq265 -- superposition 265,2897
  have eq5141 (X0 : G) : (sK1 ◇ (((sKf3 ◇ X0) ◇ sKf6) ◇ sKf3)) = ((X0 ◇ (sKf4 ◇ sKf3)) ◇ sK0) := superpose eq1020 eq5111 -- forward demodulation 5111,1020
  have eq5193 (X0 : G) : (sK1 ◇ (((sKf3 ◇ X0) ◇ sKf6) ◇ sKf3)) = ((X0 ◇ sKf4) ◇ sK0) := superpose eq1020 eq5141 -- forward demodulation 5141,1020
  have eq5231 (X0 : G) : ((X0 ◇ sKf4) ◇ sK0) = X0 := superpose eq84 eq5193 -- forward demodulation 5193,84
  have eq9143 (X0 : G) : ((((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf6) ◇ sK1) ◇ sKf3) = X0 := superpose eq911 eq4365 -- superposition 4365,911
  have eq9190 (X0 : G) : (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf6) ◇ sK1) = X0 := superpose eq1020 eq9143 -- forward demodulation 9143,1020
  have eq9252 (X0 : G) : ((X0 ◇ sKf6) ◇ sK1) = X0 := superpose eq5088 eq9190 -- forward demodulation 9190,5088
  have eq10200 (X0 X1 : G) : ((sKf3 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ X0)) = X1 := superpose eq5231 eq4366 -- forward demodulation 4366,5231
  have eq10376 (X0 : G) : sK1 = ((sKf3 ◇ X0) ◇ (sKf6 ◇ X0)) := superpose eq46 eq10200 -- superposition 10200,46
  have eq21420 : sK1 = ((sKf3 ◇ sK2) ◇ sKf7) := superpose eq51 eq10376 -- superposition 10376,51
  have eq21736 : sK1 = ((sKf3 ◇ sK2) ◇ sKf7) := mod_symm eq21420 -- definition folding 21420
  have eq21739 : sK2 = ((sKf3 ◇ sKf7) ◇ sK1) := superpose eq21736 eq10200 -- superposition 10200,21736
  have eq22013 : sK2 = ((sKf3 ◇ sKf7) ◇ sK1) := mod_symm eq21739 -- definition folding 21739
  have eq22029 (X0 : G) : sK0 = (sK1 ◇ ((sKf4 ◇ sK2) ◇ (((((X0 ◇ X0) ◇ (sKf3 ◇ sKf7)) ◇ sKf6) ◇ sKf3) ◇ sK1))) := superpose eq22013 eq154 -- superposition 154,22013
  have eq22065 (X0 : G) : sK0 = (sK1 ◇ ((sKf4 ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (sKf3 ◇ sKf7)) ◇ sKf6) ◇ sK1))) := superpose eq1020 eq22029 -- forward demodulation 22029,1020
  have eq22075 (X0 : G) : sK0 = (sK1 ◇ ((sKf4 ◇ sK2) ◇ ((X0 ◇ X0) ◇ (sKf3 ◇ sKf7)))) := superpose eq9252 eq22065 -- forward demodulation 22065,9252
  have eq22080 : sK0 = (sK1 ◇ ((sKf4 ◇ sK2) ◇ (sKf3 ◇ (sKf3 ◇ sKf7)))) := superpose eq810 eq22075 -- forward demodulation 22075,810
  have eq22082 : sK0 = (sK1 ◇ ((sKf4 ◇ sK2) ◇ sKf7)) := superpose eq5088 eq22080 -- forward demodulation 22080,5088
  have eq22084 : sK0 = (sK1 ◇ (sKf5 ◇ sKf7)) := superpose eq41 eq22082 -- forward demodulation 22082,41
  have eq22086 : sK0 = (sK1 ◇ sKf8) := superpose eq56 eq22084 -- forward demodulation 22084,56
  have eq22089 : sK0 = sKf9 := superpose eq61 eq22086 -- forward demodulation 22086,61
  subsumption eq22089 eq26

set_option maxHeartbeats 1500000 in
theorem Equation67958182_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation67958182 G) : Equation42323216 G := by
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
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X3) ◇ (((X3 ◇ X3) ◇ X2) ◇ X3)))) = X0 := mod_symm (h ..)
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
  have eq23 (X0 X1 X2 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ X2) ◇ (((X2 ◇ X2) ◇ X0) ◇ X2)))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq25 (X0 X1 : G) : sK1 = ((X0 ◇ X0) ◇ (X1 ◇ (sKf3 ◇ ((sKf3 ◇ X1) ◇ sK1)))) := superpose eq9 eq6 -- superposition 6,9
  have eq26 (X0 X1 : G) : sK1 = ((X0 ◇ X0) ◇ (X1 ◇ (sKf9 ◇ (((sKf8 ◇ sKf8) ◇ X1) ◇ sKf8)))) := superpose eq21 eq6 -- superposition 6,21
  have eq28 (X0 X1 : G) : sKf3 = ((X0 ◇ X0) ◇ (X1 ◇ (sKf6 ◇ (((sK1 ◇ sK1) ◇ X1) ◇ sK1)))) := superpose eq15 eq6 -- superposition 6,15
  have eq35 (X0 X1 : G) : sKf3 = ((X0 ◇ X0) ◇ (X1 ◇ (sKf6 ◇ ((sKf3 ◇ X1) ◇ sK1)))) := superpose eq9 eq28 -- forward demodulation 28,9
  have eq36 (X0 : G) : sK1 = (sKf3 ◇ (X0 ◇ (sKf3 ◇ ((sKf3 ◇ X0) ◇ sK1)))) := superpose eq9 eq25 -- superposition 25,9
  have eq37 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ (sK0 ◇ (sKf3 ◇ (sKf4 ◇ sK1)))) := superpose eq11 eq25 -- superposition 25,11
  have eq42 : sK1 = (sKf3 ◇ (sK0 ◇ (sKf3 ◇ (sKf4 ◇ sK1)))) := superpose eq11 eq36 -- superposition 36,11
  have eq51 (X0 X1 : G) : sKf3 = ((X0 ◇ X0) ◇ (X1 ◇ (sK1 ◇ ((((sK0 ◇ (sKf3 ◇ (sKf4 ◇ sK1))) ◇ (sK0 ◇ (sKf3 ◇ (sKf4 ◇ sK1)))) ◇ X1) ◇ (sK0 ◇ (sKf3 ◇ (sKf4 ◇ sK1))))))) := superpose eq42 eq6 -- superposition 6,42
  have eq62 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X0 ◇ X0) ◇ (X1 ◇ (sK1 ◇ ((((sK0 ◇ (sKf3 ◇ (sKf4 ◇ sK1))) ◇ (sK0 ◇ (sKf3 ◇ (sKf4 ◇ sK1)))) ◇ X1) ◇ (sK0 ◇ (sKf3 ◇ (sKf4 ◇ sK1))))))) := superpose eq37 eq6 -- superposition 6,37
  have eq63 (X2 : G) : sKf3 = (X2 ◇ X2) := superpose eq51 eq62 -- forward demodulation 62,51
  have eq68 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (sKf3 ◇ ((sKf3 ◇ X1) ◇ X2)))) = X2 := superpose eq63 eq6 -- superposition 6,63
  have eq69 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ sKf3)) := superpose eq63 eq6 -- superposition 6,63
  have eq76 (X1 X2 : G) : ((X2 ◇ X2) ◇ X1) = (sKf3 ◇ (X1 ◇ sKf3)) := superpose eq63 eq69 -- forward demodulation 69,63
  have eq77 (X1 X2 : G) : (sKf3 ◇ (X1 ◇ (sKf3 ◇ ((sKf3 ◇ X1) ◇ X2)))) = X2 := superpose eq63 eq68 -- forward demodulation 68,63
  have eq81 (X1 : G) : (sKf3 ◇ X1) = (sKf3 ◇ (X1 ◇ sKf3)) := superpose eq63 eq76 -- forward demodulation 76,63
  have eq110 (X0 : G) : (sKf3 ◇ (sK0 ◇ (sKf3 ◇ (sKf4 ◇ X0)))) = X0 := superpose eq11 eq77 -- superposition 77,11
  have eq111 (X0 : G) : (sKf3 ◇ (sK1 ◇ (sKf3 ◇ (sKf6 ◇ X0)))) = X0 := superpose eq15 eq77 -- superposition 77,15
  have eq118 (X0 : G) : (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ X0)))) = X0 := superpose eq63 eq77 -- superposition 77,63
  have eq119 (X0 X1 X2 : G) : (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ X0))) = (X1 ◇ ((X0 ◇ X2) ◇ (((X2 ◇ X2) ◇ X1) ◇ X2))) := superpose eq6 eq77 -- superposition 77,6
  have eq126 (X0 : G) : sKf3 = (sKf3 ◇ (X0 ◇ (sKf3 ◇ (sKf3 ◇ X0)))) := superpose eq81 eq77 -- superposition 77,81
  have eq138 (X0 X1 X2 : G) : (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ X0))) = (X1 ◇ ((X0 ◇ X2) ◇ ((sKf3 ◇ X1) ◇ X2))) := superpose eq63 eq119 -- forward demodulation 119,63
  have eq143 : sK2 = (sKf3 ◇ (sK0 ◇ (sKf3 ◇ sKf5))) := superpose eq13 eq110 -- superposition 110,13
  have eq189 : sK2 = (sKf3 ◇ (sK1 ◇ (sKf3 ◇ sKf7))) := superpose eq17 eq111 -- superposition 111,17
  have eq193 : sKf3 = (sKf3 ◇ (sK1 ◇ (sKf3 ◇ sKf6))) := superpose eq81 eq111 -- superposition 111,81
  have eq213 (X0 X1 : G) : sKf3 = ((X0 ◇ X0) ◇ (X1 ◇ (sKf3 ◇ ((((sK1 ◇ (sKf3 ◇ sKf6)) ◇ (sK1 ◇ (sKf3 ◇ sKf6))) ◇ X1) ◇ (sK1 ◇ (sKf3 ◇ sKf6)))))) := superpose eq193 eq6 -- superposition 6,193
  have eq214 (X0 X1 : G) : sKf3 = ((X0 ◇ X0) ◇ (X1 ◇ (sKf3 ◇ ((sKf3 ◇ X1) ◇ (sK1 ◇ (sKf3 ◇ sKf6)))))) := superpose eq63 eq213 -- forward demodulation 213,63
  have eq217 (X1 : G) : sKf3 = (sKf3 ◇ (X1 ◇ (sKf3 ◇ ((sKf3 ◇ X1) ◇ (sK1 ◇ (sKf3 ◇ sKf6)))))) := superpose eq63 eq214 -- forward demodulation 214,63
  have eq219 : sKf3 = (sK1 ◇ (sKf3 ◇ sKf6)) := superpose eq77 eq217 -- forward demodulation 217,77
  have eq243 (X0 X1 : G) : (X1 ◇ (sKf3 ◇ ((sKf3 ◇ X1) ◇ X0))) = (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ X0))) := superpose eq77 eq118 -- superposition 118,77
  have eq245 (X0 : G) : (sK1 ◇ (sKf3 ◇ (sKf6 ◇ X0))) = (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ X0))) := superpose eq111 eq118 -- superposition 118,111
  have eq251 (X0 : G) : (X0 ◇ sKf3) = (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ X0)))) := superpose eq81 eq118 -- superposition 118,81
  have eq279 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq118 eq251 -- forward demodulation 251,118
  have eq285 (X0 X1 : G) : (sK1 ◇ (sKf3 ◇ (sKf6 ◇ X0))) = (X1 ◇ (sKf3 ◇ ((sKf3 ◇ X1) ◇ X0))) := superpose eq245 eq243 -- forward demodulation 243,245
  have eq312 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ sKf3) ◇ ((sKf3 ◇ sKf3) ◇ X0)))) = X2 := superpose eq279 eq6 -- superposition 6,279
  have eq324 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ sKf3) ◇ (sKf3 ◇ X0)))) = X2 := superpose eq63 eq312 -- forward demodulation 312,63
  have eq329 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X0 ◇ (X2 ◇ (sKf3 ◇ X0)))) = X2 := superpose eq279 eq324 -- forward demodulation 324,279
  have eq332 (X0 X2 : G) : (sKf3 ◇ (X0 ◇ (X2 ◇ (sKf3 ◇ X0)))) = X2 := superpose eq63 eq329 -- forward demodulation 329,63
  have eq371 (X0 : G) : (X0 ◇ (sKf3 ◇ (sKf3 ◇ X0))) = (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ sKf3))) := superpose eq126 eq118 -- superposition 118,126
  have eq379 (X0 : G) : (X0 ◇ (sKf3 ◇ (sKf3 ◇ X0))) = (sK1 ◇ (sKf3 ◇ (sKf6 ◇ sKf3))) := superpose eq245 eq371 -- forward demodulation 371,245
  have eq407 (X0 : G) : (X0 ◇ (sKf3 ◇ (sKf3 ◇ X0))) = (sK1 ◇ (sKf3 ◇ sKf6)) := superpose eq81 eq379 -- forward demodulation 379,81
  have eq427 (X0 : G) : sKf3 = (X0 ◇ (sKf3 ◇ (sKf3 ◇ X0))) := superpose eq219 eq407 -- forward demodulation 407,219
  have eq466 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (sKf3 ◇ ((((sKf3 ◇ (sKf3 ◇ X2)) ◇ (sKf3 ◇ (sKf3 ◇ X2))) ◇ X1) ◇ (sKf3 ◇ (sKf3 ◇ X2)))))) = X2 := superpose eq427 eq6 -- superposition 6,427
  have eq489 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (sKf3 ◇ ((sKf3 ◇ X1) ◇ (sKf3 ◇ (sKf3 ◇ X2)))))) = X2 := superpose eq63 eq466 -- forward demodulation 466,63
  have eq518 (X0 X2 : G) : ((X0 ◇ X0) ◇ (sK1 ◇ (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sKf3 ◇ X2)))))) = X2 := superpose eq285 eq489 -- forward demodulation 489,285
  have eq529 (X2 : G) : (sKf3 ◇ (sK1 ◇ (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sKf3 ◇ X2)))))) = X2 := superpose eq63 eq518 -- forward demodulation 518,63
  have eq533 (X2 : G) : (sKf3 ◇ (sKf3 ◇ X2)) = X2 := superpose eq111 eq529 -- forward demodulation 529,111
  have eq562 (X0 : G) : (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ sKf3))) = (X0 ◇ (sKf6 ◇ ((sKf3 ◇ X0) ◇ sK1))) := superpose eq35 eq77 -- superposition 77,35
  have eq565 (X0 : G) : (sK1 ◇ (sKf3 ◇ (sKf6 ◇ sKf3))) = (X0 ◇ (sKf6 ◇ ((sKf3 ◇ X0) ◇ sK1))) := superpose eq245 eq562 -- forward demodulation 562,245
  have eq590 (X0 : G) : (sK1 ◇ (sKf3 ◇ sKf6)) = (X0 ◇ (sKf6 ◇ ((sKf3 ◇ X0) ◇ sK1))) := superpose eq81 eq565 -- forward demodulation 565,81
  have eq608 (X0 : G) : sKf3 = (X0 ◇ (sKf6 ◇ ((sKf3 ◇ X0) ◇ sK1))) := superpose eq219 eq590 -- forward demodulation 590,219
  have eq648 (X0 : G) : (sKf3 ◇ X0) = (sK1 ◇ (sKf3 ◇ (sKf6 ◇ X0))) := superpose eq111 eq533 -- superposition 533,111
  have eq651 : (sK0 ◇ (sKf3 ◇ sKf5)) = (sKf3 ◇ sK2) := superpose eq143 eq533 -- superposition 533,143
  have eq1222 (X0 : G) : (sKf3 ◇ (X0 ◇ (sKf3 ◇ sKf3))) = (sKf6 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sK1)) := superpose eq608 eq77 -- superposition 77,608
  have eq1249 (X0 : G) : (sKf3 ◇ (X0 ◇ (sKf3 ◇ sKf3))) = (sKf6 ◇ (X0 ◇ sK1)) := superpose eq533 eq1222 -- forward demodulation 1222,533
  have eq1291 (X0 : G) : (sKf3 ◇ (X0 ◇ sKf3)) = (sKf6 ◇ (X0 ◇ sK1)) := superpose eq63 eq1249 -- forward demodulation 1249,63
  have eq1326 (X0 : G) : (sKf3 ◇ X0) = (sKf6 ◇ (X0 ◇ sK1)) := superpose eq81 eq1291 -- forward demodulation 1291,81
  have eq1376 (X0 : G) : (X0 ◇ sK1) = (sKf3 ◇ (sK1 ◇ (sKf3 ◇ (sKf3 ◇ X0)))) := superpose eq1326 eq111 -- superposition 111,1326
  have eq1379 (X0 : G) : (sKf3 ◇ (sK1 ◇ X0)) = (X0 ◇ sK1) := superpose eq533 eq1376 -- forward demodulation 1376,533
  have eq1410 : sK2 = ((sKf3 ◇ sKf7) ◇ sK1) := superpose eq1379 eq189 -- superposition 189,1379
  have eq1737 (X0 X1 X2 X3 : G) : (sKf3 ◇ (((X1 ◇ ((X0 ◇ X2) ◇ (((X2 ◇ X2) ◇ X1) ◇ X2))) ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X2 ◇ X2) ◇ X1) ◇ X2)))) ◇ ((X3 ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X2 ◇ X2) ◇ X1) ◇ X2)))) ◇ X0))) = X3 := superpose eq6 eq23 -- superposition 23,6
  have eq1746 (X0 X1 X2 : G) : (sKf3 ◇ (X1 ◇ X0)) = ((X0 ◇ X2) ◇ (((X2 ◇ X2) ◇ (sKf3 ◇ X1)) ◇ X2)) := superpose eq23 eq77 -- superposition 77,23
  have eq1750 (X0 X1 : G) : ((X0 ◇ X1) ◇ (((X1 ◇ X1) ◇ sKf3) ◇ X1)) = X0 := superpose eq23 eq533 -- superposition 533,23
  have eq1787 (X0 X1 : G) : ((X0 ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) = X0 := superpose eq279 eq1750 -- forward demodulation 1750,279
  have eq1791 (X0 X1 X2 : G) : (sKf3 ◇ (X1 ◇ X0)) = ((X0 ◇ X2) ◇ ((sKf3 ◇ (sKf3 ◇ X1)) ◇ X2)) := superpose eq63 eq1746 -- forward demodulation 1746,63
  have eq1800 (X0 X1 X2 X3 : G) : (sKf3 ◇ (((X1 ◇ ((X0 ◇ X2) ◇ ((sKf3 ◇ X1) ◇ X2))) ◇ (X1 ◇ ((X0 ◇ X2) ◇ ((sKf3 ◇ X1) ◇ X2)))) ◇ ((X3 ◇ (X1 ◇ ((X0 ◇ X2) ◇ ((sKf3 ◇ X1) ◇ X2)))) ◇ X0))) = X3 := superpose eq63 eq1737 -- forward demodulation 1737,63
  have eq1888 (X0 X1 : G) : ((X0 ◇ X1) ◇ (sKf3 ◇ X1)) = X0 := superpose eq63 eq1787 -- forward demodulation 1787,63
  have eq1892 (X0 X1 X2 : G) : (sKf3 ◇ (X1 ◇ X0)) = ((X0 ◇ X2) ◇ (X1 ◇ X2)) := superpose eq533 eq1791 -- forward demodulation 1791,533
  have eq1900 (X0 X3 : G) : (sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ (sKf3 ◇ X0))) ◇ (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ X0)))) ◇ ((X3 ◇ (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ X0)))) ◇ X0))) = X3 := superpose eq138 eq1800 -- forward demodulation 1800,138
  have eq1960 (X0 X3 : G) : (sKf3 ◇ (((sK1 ◇ (sKf3 ◇ (sKf6 ◇ X0))) ◇ (sK1 ◇ (sKf3 ◇ (sKf6 ◇ X0)))) ◇ ((X3 ◇ (sK1 ◇ (sKf3 ◇ (sKf6 ◇ X0)))) ◇ X0))) = X3 := superpose eq245 eq1900 -- forward demodulation 1900,245
  have eq1996 (X0 X3 : G) : (sKf3 ◇ (((sKf3 ◇ X0) ◇ (sKf3 ◇ X0)) ◇ ((X3 ◇ (sKf3 ◇ X0)) ◇ X0))) = X3 := superpose eq648 eq1960 -- forward demodulation 1960,648
  have eq2011 (X0 X3 : G) : (sKf3 ◇ (sKf3 ◇ ((X3 ◇ (sKf3 ◇ X0)) ◇ X0))) = X3 := superpose eq1888 eq1996 -- forward demodulation 1996,1888
  have eq2016 (X0 X3 : G) : ((X3 ◇ (sKf3 ◇ X0)) ◇ X0) = X3 := superpose eq533 eq2011 -- forward demodulation 2011,533
  have eq2106 : sK0 = ((sKf3 ◇ sK2) ◇ sKf5) := superpose eq651 eq2016 -- superposition 2016,651
  have eq2587 : sKf5 = (sKf8 ◇ (sKf3 ◇ sKf7)) := superpose eq19 eq1888 -- superposition 1888,19
  have eq3415 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ X0)) := superpose eq1888 eq332 -- superposition 332,1888
  have eq3475 (X0 X1 : G) : (sKf3 ◇ X0) = (X1 ◇ (X0 ◇ (sKf3 ◇ X1))) := superpose eq332 eq533 -- superposition 533,332
  have eq3742 (X0 X1 X2 X3 : G) : sK1 = ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ X3) ◇ (((X3 ◇ X3) ◇ X2) ◇ X3))) ◇ (sKf9 ◇ (X0 ◇ sKf8)))) := superpose eq6 eq26 -- superposition 26,6
  have eq3793 (X0 X1 X2 X3 : G) : sK1 = ((X1 ◇ X1) ◇ ((X2 ◇ (sKf3 ◇ (((X3 ◇ X3) ◇ X2) ◇ X0))) ◇ (sKf9 ◇ (X0 ◇ sKf8)))) := superpose eq1892 eq3742 -- forward demodulation 3742,1892
  have eq3824 (X0 X1 X2 X3 : G) : sK1 = ((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X2))) ◇ (sKf9 ◇ (X0 ◇ sKf8)))) := superpose eq3415 eq3793 -- forward demodulation 3793,3415
  have eq3850 (X0 X1 X2 : G) : sK1 = ((X1 ◇ X1) ◇ ((X2 ◇ (X0 ◇ (sKf3 ◇ X2))) ◇ (sKf9 ◇ (X0 ◇ sKf8)))) := superpose eq63 eq3824 -- forward demodulation 3824,63
  have eq3867 (X0 X1 : G) : sK1 = ((X1 ◇ X1) ◇ ((sKf3 ◇ X0) ◇ (sKf9 ◇ (X0 ◇ sKf8)))) := superpose eq3475 eq3850 -- forward demodulation 3850,3475
  have eq3875 (X0 : G) : sK1 = (sKf3 ◇ ((sKf3 ◇ X0) ◇ (sKf9 ◇ (X0 ◇ sKf8)))) := superpose eq63 eq3867 -- forward demodulation 3867,63
  have eq3882 (X0 : G) : sK1 = ((sKf9 ◇ (X0 ◇ sKf8)) ◇ (sKf3 ◇ X0)) := superpose eq3415 eq3875 -- forward demodulation 3875,3415
  have eq4001 : (sKf3 ◇ sKf5) = ((sKf3 ◇ sKf7) ◇ sKf8) := superpose eq2587 eq3415 -- superposition 3415,2587
  have eq4626 (X0 : G) : (sK1 ◇ X0) = (sKf9 ◇ (X0 ◇ sKf8)) := superpose eq3882 eq2016 -- superposition 2016,3882
  have eq4769 (X0 : G) : (sKf3 ◇ (sK1 ◇ X0)) = ((X0 ◇ sKf8) ◇ sKf9) := superpose eq4626 eq3415 -- superposition 3415,4626
  have eq4776 (X0 : G) : (X0 ◇ sK1) = ((X0 ◇ sKf8) ◇ sKf9) := superpose eq3415 eq4769 -- forward demodulation 4769,3415
  have eq4802 : ((sKf3 ◇ sKf7) ◇ sK1) = ((sKf3 ◇ sKf5) ◇ sKf9) := superpose eq4001 eq4776 -- superposition 4776,4001
  have eq4830 : sK2 = ((sKf3 ◇ sKf5) ◇ sKf9) := superpose eq1410 eq4802 -- forward demodulation 4802,1410
  have eq4852 : sKf9 = (sKf3 ◇ (sKf5 ◇ (sKf3 ◇ sK2))) := superpose eq4830 eq77 -- superposition 77,4830
  have eq4859 : sKf9 = ((sKf3 ◇ sK2) ◇ sKf5) := superpose eq3415 eq4852 -- forward demodulation 4852,3415
  have eq4862 : sK0 = sKf9 := superpose eq2106 eq4859 -- forward demodulation 4859,2106
  subsumption eq4862 eq22

set_option maxHeartbeats 1500000 in
theorem Equation68185686_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation68185686 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2)))) = X0 := mod_symm (h ..)
    have eq7 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ ((X0 ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2))) ◇ (X1 ◇ ((X0 ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2)))) ◇ ((X1 ◇ ((X0 ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2))) ◇ ((X4 ◇ X0) ◇ ((X5 ◇ X5) ◇ (X1 ◇ X1))))) = X4 := superpose eq6 eq6 -- superposition 6,6
    have eq9 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X2) = ((((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) ◇ ((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1))) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X2)))) := superpose eq6 eq6 -- superposition 6,6
    have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X2 ◇ ((X3 ◇ ((X0 ◇ (X4 ◇ X3)) ◇ ((X5 ◇ X5) ◇ X4))) ◇ X1)) ◇ X0))) = X2 := superpose eq6 eq6 -- superposition 6,6
    have eq104 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ ((X1 ◇ (X4 ◇ X3)) ◇ ((X5 ◇ X5) ◇ X4))) ◇ (X3 ◇ ((X1 ◇ (X4 ◇ X3)) ◇ ((X5 ◇ X5) ◇ X4)))) = ((((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ ((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3)))) ◇ (((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ (X0 ◇ X1))) := superpose eq8 eq10 -- superposition 10,8
    have eq1632 (X0 X1 X2 X3 : G) : (X1 ◇ X1) = ((X0 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2))) ◇ (X0 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2)))) := superpose eq104 eq9 -- superposition 9,104
    have eq1742 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ ((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2))) ◇ ((X4 ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X0)))) = X4 := superpose eq1632 eq10 -- superposition 10,1632
    have eq1990 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((((X2 ◇ X2) ◇ X1) ◇ ((((X3 ◇ (X4 ◇ X0)) ◇ ((X5 ◇ X5) ◇ X4)) ◇ (X3 ◇ ((X6 ◇ X6) ◇ X0))) ◇ X2)) ◇ (X0 ◇ X0))) ◇ ((X7 ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X1)))) = X7 := superpose eq9 eq1742 -- superposition 1742,9
    have eq6877 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ X0) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) := superpose eq1990 eq10 -- superposition 10,1990
    have eq7365 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((X2 ◇ X2) ◇ X1) := superpose eq6877 eq6877 -- superposition 6877,6877
    have eq8640 (X0 X1 X2 X3 X4 X5 X6 : G) : (X6 ◇ X6) = ((X5 ◇ X5) ◇ (X5 ◇ (((X0 ◇ X0) ◇ ((X1 ◇ ((X2 ◇ (X3 ◇ X1)) ◇ ((X4 ◇ X4) ◇ X3))) ◇ X5)) ◇ X2))) := superpose eq7365 eq10 -- superposition 10,7365
    have eq8643 (X0 X6 : G) : (X0 ◇ X0) = (X6 ◇ X6) := superpose eq10 eq8640 -- forward demodulation 8640,10
    have eq8985 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq8643 eq7 -- superposition 7,8643
    subsumption eq8985 eq8643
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
  have eq7 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ (X2 ◇ X1)) ◇ ((X3 ◇ X3) ◇ X2)))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq10 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 10
  have eq11 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 12
  have eq13 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 14
  have eq15 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 16
  have eq17 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 18
  have eq19 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 20
  have eq21 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 22
  have eq23 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq22 ..) -- reorient equations 22
  have eq24 : sK0 ≠ sKf9 := mod_symm eq9 -- definition folding 9,23,21,19,17,11,15,13,11
  have eq32 (X0 : G) : (X0 ◇ X0) = sKf3 := superpose eq8 eq11 -- superposition 11,8
  have eq41 (X0 X1 X2 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ sKf3) ◇ ((X2 ◇ X2) ◇ X0)))) = X1 := superpose eq32 eq7 -- superposition 7,32
  have eq46 (X0 X1 : G) : ((sKf8 ◇ sKf8) ◇ (sKf8 ◇ ((X0 ◇ sKf9) ◇ ((X1 ◇ X1) ◇ sK1)))) = X0 := superpose eq23 eq7 -- superposition 7,23
  have eq48 (X0 X1 : G) : ((sK1 ◇ sK1) ◇ (sK1 ◇ ((X0 ◇ sKf6) ◇ ((X1 ◇ X1) ◇ sKf3)))) = X0 := superpose eq17 eq7 -- superposition 7,17
  have eq51 (X0 X1 : G) : ((sK2 ◇ sK2) ◇ (sK2 ◇ ((X0 ◇ sKf7) ◇ ((X1 ◇ X1) ◇ sKf6)))) = X0 := superpose eq19 eq7 -- superposition 7,19
  have eq52 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ (sKf3 ◇ ((X2 ◇ X2) ◇ X1)))) := superpose eq32 eq7 -- superposition 7,32
  have eq55 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X2) = ((((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) ◇ ((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1))) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X2)))) := superpose eq7 eq7 -- superposition 7,7
  have eq61 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ sKf3))) = X1 := superpose eq32 eq7 -- superposition 7,32
  have eq66 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ (sKf3 ◇ X0)) ◇ sKf3))) = X1 := superpose eq32 eq61 -- forward demodulation 61,32
  have eq70 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) ◇ ((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1))) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X1)) ◇ (X0 ◇ (sKf3 ◇ X2)))) := superpose eq32 eq55 -- forward demodulation 55,32
  have eq73 (X0 X1 : G) : (X1 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ (sKf3 ◇ (sKf3 ◇ X1)))) := superpose eq32 eq52 -- forward demodulation 52,32
  have eq74 (X0 : G) : ((sK2 ◇ sK2) ◇ (sK2 ◇ ((X0 ◇ sKf7) ◇ (sKf3 ◇ sKf6)))) = X0 := superpose eq32 eq51 -- forward demodulation 51,32
  have eq77 (X0 : G) : ((sK1 ◇ sK1) ◇ (sK1 ◇ ((X0 ◇ sKf6) ◇ (sKf3 ◇ sKf3)))) = X0 := superpose eq32 eq48 -- forward demodulation 48,32
  have eq79 (X0 : G) : ((sKf8 ◇ sKf8) ◇ (sKf8 ◇ ((X0 ◇ sKf9) ◇ (sKf3 ◇ sK1)))) = X0 := superpose eq32 eq46 -- forward demodulation 46,32
  have eq84 (X0 X1 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ sKf3) ◇ (sKf3 ◇ X0)))) = X1 := superpose eq32 eq41 -- forward demodulation 41,32
  have eq91 (X0 X1 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ (sKf3 ◇ X0)) ◇ sKf3))) = X1 := superpose eq32 eq66 -- forward demodulation 66,32
  have eq93 (X0 X1 X2 : G) : (X2 ◇ X2) = ((((X0 ◇ (X1 ◇ X2)) ◇ (sKf3 ◇ X1)) ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (sKf3 ◇ X1))) ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (sKf3 ◇ X1)) ◇ (X0 ◇ (sKf3 ◇ X2)))) := superpose eq32 eq70 -- forward demodulation 70,32
  have eq96 (X0 X1 : G) : (X1 ◇ X0) = (sKf3 ◇ (X0 ◇ (sKf3 ◇ (sKf3 ◇ X1)))) := superpose eq32 eq73 -- forward demodulation 73,32
  have eq97 (X0 : G) : (sKf3 ◇ (sK2 ◇ ((X0 ◇ sKf7) ◇ (sKf3 ◇ sKf6)))) = X0 := superpose eq32 eq74 -- forward demodulation 74,32
  have eq100 (X0 : G) : ((sK1 ◇ sK1) ◇ (sK1 ◇ ((X0 ◇ sKf6) ◇ sKf3))) = X0 := superpose eq32 eq77 -- forward demodulation 77,32
  have eq102 (X0 : G) : ((sKf8 ◇ sKf8) ◇ (sKf8 ◇ ((X0 ◇ sKf9) ◇ sKf6))) = X0 := superpose eq17 eq79 -- forward demodulation 79,17
  have eq111 (X0 X1 X2 : G) : (X2 ◇ X2) = (sKf3 ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (sKf3 ◇ X1)) ◇ (X0 ◇ (sKf3 ◇ X2)))) := superpose eq32 eq93 -- forward demodulation 93,32
  have eq114 (X0 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ sKf6) ◇ sKf3))) = X0 := superpose eq11 eq100 -- forward demodulation 100,11
  have eq116 (X0 : G) : (sKf3 ◇ (sKf8 ◇ ((X0 ◇ sKf9) ◇ sKf6))) = X0 := superpose eq32 eq102 -- forward demodulation 102,32
  have eq118 (X0 X1 X2 : G) : sKf3 = (sKf3 ◇ (((X0 ◇ (X1 ◇ X2)) ◇ (sKf3 ◇ X1)) ◇ (X0 ◇ (sKf3 ◇ X2)))) := superpose eq32 eq111 -- forward demodulation 111,32
  have eq141 : sKf6 = (sKf3 ◇ (sK1 ◇ (sKf3 ◇ sKf3))) := superpose eq32 eq114 -- superposition 114,32
  have eq150 : sKf6 = (sKf3 ◇ (sK1 ◇ sKf3)) := superpose eq32 eq141 -- forward demodulation 141,32
  have eq189 : sKf9 = (sKf3 ◇ (sKf8 ◇ (sKf3 ◇ sKf6))) := superpose eq32 eq116 -- superposition 116,32
  have eq211 : sKf5 = (sKf3 ◇ (sK2 ◇ (sKf8 ◇ (sKf3 ◇ sKf6)))) := superpose eq21 eq97 -- superposition 97,21
  have eq272 (X0 : G) : (sKf3 ◇ (sK0 ◇ ((X0 ◇ sKf3) ◇ sKf4))) = X0 := superpose eq13 eq84 -- superposition 84,13
  have eq288 (X0 : G) : (sKf3 ◇ (sKf3 ◇ ((X0 ◇ sKf3) ◇ sKf3))) = X0 := superpose eq32 eq84 -- superposition 84,32
  have eq389 (X0 : G) : ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ (X0 ◇ (sKf3 ◇ sKf3)))) = X0 := superpose eq91 eq7 -- superposition 7,91
  have eq392 (X0 : G) : (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf3))) = X0 := superpose eq32 eq389 -- forward demodulation 389,32
  have eq412 : sK1 = (sKf3 ◇ sKf6) := superpose eq150 eq392 -- superposition 392,150
  have eq415 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq392 eq288 -- superposition 288,392
  have eq456 : sKf5 = (sKf3 ◇ (sK2 ◇ (sKf8 ◇ sK1))) := superpose eq412 eq211 -- superposition 211,412
  have eq458 : sKf9 = (sKf3 ◇ (sKf8 ◇ sK1)) := superpose eq412 eq189 -- superposition 189,412
  have eq475 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq415 eq392 -- superposition 392,415
  have eq484 (X0 X1 X2 : G) : ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ ((X1 ◇ X0) ◇ ((X2 ◇ X2) ◇ X0)))) = X1 := superpose eq415 eq7 -- superposition 7,415
  have eq495 (X0 X1 : G) : ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ ((X1 ◇ X0) ◇ (sKf3 ◇ X0)))) = X1 := superpose eq32 eq484 -- forward demodulation 484,32
  have eq499 (X0 X1 : G) : (sKf3 ◇ (sKf3 ◇ ((X1 ◇ X0) ◇ (sKf3 ◇ X0)))) = X1 := superpose eq32 eq495 -- forward demodulation 495,32
  have eq501 (X0 X1 : G) : ((X1 ◇ X0) ◇ (sKf3 ◇ X0)) = X1 := superpose eq475 eq499 -- forward demodulation 499,475
  have eq708 (X0 : G) : (sKf3 ◇ X0) = (sK0 ◇ ((X0 ◇ sKf3) ◇ sKf4)) := superpose eq272 eq475 -- superposition 475,272
  have eq724 : (sKf8 ◇ sK1) = (sKf3 ◇ sKf9) := superpose eq458 eq475 -- superposition 475,458
  have eq779 (X0 : G) : (sKf3 ◇ X0) = (sK0 ◇ (X0 ◇ sKf4)) := superpose eq415 eq708 -- forward demodulation 708,415
  have eq1050 : sKf4 = (sKf5 ◇ (sKf3 ◇ sK2)) := superpose eq15 eq501 -- superposition 501,15
  have eq1094 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ (X0 ◇ sKf3))) := superpose eq501 eq91 -- superposition 91,501
  have eq1108 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ X0)) := superpose eq415 eq1094 -- forward demodulation 1094,415
  have eq2225 : sKf3 = (sKf3 ◇ ((sKf5 ◇ (sKf3 ◇ sK2)) ◇ (sKf3 ◇ (sKf3 ◇ (sKf8 ◇ sK1))))) := superpose eq456 eq118 -- superposition 118,456
  have eq2486 : sKf3 = ((sKf8 ◇ sK1) ◇ (sKf5 ◇ (sKf3 ◇ sK2))) := superpose eq96 eq2225 -- forward demodulation 2225,96
  have eq2689 : sKf3 = ((sKf8 ◇ sK1) ◇ sKf4) := superpose eq1050 eq2486 -- forward demodulation 2486,1050
  have eq2862 : sKf3 = ((sKf3 ◇ sKf9) ◇ sKf4) := superpose eq724 eq2689 -- forward demodulation 2689,724
  have eq3122 : (sK0 ◇ sKf3) = (sKf3 ◇ (sKf3 ◇ sKf9)) := superpose eq2862 eq779 -- superposition 779,2862
  have eq3139 : (sK0 ◇ sKf3) = (sKf9 ◇ sKf3) := superpose eq1108 eq3122 -- forward demodulation 3122,1108
  have eq3146 : sKf9 = (sK0 ◇ sKf3) := superpose eq415 eq3139 -- forward demodulation 3139,415
  have eq3151 : sK0 = sKf9 := superpose eq415 eq3146 -- forward demodulation 3146,415
  subsumption eq3151 eq24

set_option maxHeartbeats 1500000 in
theorem Equation68189903_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation68189903 G) : Equation42323216 G := by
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
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (X3 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X3)))) = X0 := mod_symm (h ..)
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
  have eq23 (X0 X1 X2 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X2)))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq24 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ (X3 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X3))) ◇ ((X4 ◇ X0) ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq25 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK1 ◇ ((X1 ◇ sKf3) ◇ ((X1 ◇ X1) ◇ sK1)))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq30 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf7 ◇ ((X1 ◇ sKf8) ◇ ((X1 ◇ X1) ◇ sKf5)))) = X1 := superpose eq19 eq6 -- superposition 6,19
  have eq34 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ ((X4 ◇ ((X0 ◇ (X5 ◇ X4)) ◇ ((X0 ◇ X0) ◇ X5))) ◇ X2)) ◇ X0))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq36 (X0 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ sKf3) ◇ ((X0 ◇ X0) ◇ sK1)))) = X0 := superpose eq9 eq23 -- superposition 23,9
  have eq37 (X0 : G) : (sKf3 ◇ (sKf8 ◇ ((X0 ◇ sKf9) ◇ ((X0 ◇ X0) ◇ sK1)))) = X0 := superpose eq21 eq23 -- superposition 23,21
  have eq38 (X0 : G) : (sKf3 ◇ (sK0 ◇ ((X0 ◇ sKf4) ◇ ((X0 ◇ X0) ◇ sKf3)))) = X0 := superpose eq11 eq23 -- superposition 23,11
  have eq42 (X0 : G) : (sKf3 ◇ (sKf7 ◇ ((X0 ◇ sKf8) ◇ ((X0 ◇ X0) ◇ sKf5)))) = X0 := superpose eq19 eq23 -- superposition 23,19
  have eq43 (X0 : G) : (sKf3 ◇ (sK2 ◇ ((X0 ◇ sKf7) ◇ ((X0 ◇ X0) ◇ sKf6)))) = X0 := superpose eq17 eq23 -- superposition 23,17
  have eq46 (X0 X1 : G) : sK1 = (sKf3 ◇ (X0 ◇ ((sK1 ◇ (X1 ◇ X0)) ◇ (sKf3 ◇ X1)))) := superpose eq9 eq23 -- superposition 23,9
  have eq98 : sK1 = (sKf3 ◇ (sKf7 ◇ ((sK1 ◇ sKf8) ◇ (sKf3 ◇ sKf5)))) := superpose eq9 eq42 -- superposition 42,9
  have eq103 : sK1 = (sKf3 ◇ (sKf7 ◇ (sKf9 ◇ (sKf3 ◇ sKf5)))) := superpose eq21 eq98 -- forward demodulation 98,21
  have eq109 : sKf5 = (sKf3 ◇ (sK2 ◇ (sKf8 ◇ ((sKf5 ◇ sKf5) ◇ sKf6)))) := superpose eq19 eq43 -- superposition 43,19
  have eq143 : sK1 = (sKf3 ◇ ((sKf7 ◇ (sKf9 ◇ (sKf3 ◇ sKf5))) ◇ ((sK1 ◇ sK1) ◇ (sKf3 ◇ sKf3)))) := superpose eq103 eq46 -- superposition 46,103
  have eq172 : sK1 = (sKf3 ◇ ((sKf7 ◇ (sKf9 ◇ (sKf3 ◇ sKf5))) ◇ (sKf3 ◇ (sKf3 ◇ sKf3)))) := superpose eq9 eq143 -- forward demodulation 143,9
  have eq199 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ (sK1 ◇ ((sK1 ◇ sKf3) ◇ (sKf3 ◇ sK1)))) := superpose eq9 eq25 -- superposition 25,9
  have eq207 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ (sK1 ◇ ((sK1 ◇ sKf3) ◇ sKf6))) := superpose eq15 eq199 -- forward demodulation 199,15
  have eq209 (X0 X1 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ ((sK1 ◇ ((sK1 ◇ sKf3) ◇ sKf6)) ◇ X0)) ◇ sK1))) = X1 := superpose eq207 eq23 -- superposition 23,207
  have eq292 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ (sKf7 ◇ ((sK1 ◇ sKf8) ◇ (sKf3 ◇ sKf5)))) := superpose eq9 eq30 -- superposition 30,9
  have eq300 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ (sKf7 ◇ (sKf9 ◇ (sKf3 ◇ sKf5)))) := superpose eq21 eq292 -- forward demodulation 292,21
  have eq483 (X0 : G) : sKf3 = ((X0 ◇ X0) ◇ ((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ (sK1 ◇ ((sKf3 ◇ sKf3) ◇ (sKf7 ◇ (sKf9 ◇ (sKf3 ◇ sKf5))))))) := superpose eq172 eq6 -- superposition 6,172
  have eq490 (X0 : G) : sKf3 = ((X0 ◇ X0) ◇ ((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ (sK1 ◇ sK1))) := superpose eq300 eq483 -- forward demodulation 483,300
  have eq492 (X0 : G) : sKf3 = ((X0 ◇ X0) ◇ ((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ sKf3)) := superpose eq9 eq490 -- forward demodulation 490,9
  have eq547 (X0 X1 X2 : G) : (X2 ◇ X2) = (sKf3 ◇ (((X0 ◇ (X1 ◇ (sK1 ◇ ((sK1 ◇ sKf3) ◇ sKf6)))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ sK1))) := superpose eq6 eq209 -- superposition 209,6
  have eq551 (X0 X1 : G) : sKf3 = (sKf3 ◇ (((X0 ◇ (X1 ◇ (sK1 ◇ ((sK1 ◇ sKf3) ◇ sKf6)))) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ sK1))) := superpose eq23 eq209 -- superposition 209,23
  have eq572 (X2 : G) : sKf3 = (X2 ◇ X2) := superpose eq551 eq547 -- forward demodulation 547,551
  have eq616 (X0 X1 : G) : (X1 ◇ X0) = (sKf3 ◇ (X0 ◇ (sKf3 ◇ (sKf3 ◇ X1)))) := superpose eq572 eq23 -- superposition 23,572
  have eq620 : sKf3 = (sKf3 ◇ (sK1 ◇ (sKf3 ◇ (sKf3 ◇ sK1)))) := superpose eq572 eq36 -- superposition 36,572
  have eq632 : sKf9 = (sKf3 ◇ (sKf8 ◇ (sKf3 ◇ (sKf3 ◇ sK1)))) := superpose eq572 eq37 -- superposition 37,572
  have eq671 : sKf9 = (sKf3 ◇ (sKf8 ◇ (sKf3 ◇ sKf6))) := superpose eq15 eq632 -- forward demodulation 632,15
  have eq680 : sKf3 = (sKf3 ◇ (sK1 ◇ (sKf3 ◇ sKf6))) := superpose eq15 eq620 -- forward demodulation 620,15
  have eq791 : sKf3 = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ ((sKf3 ◇ sKf3) ◇ sK1)))) := superpose eq680 eq23 -- superposition 23,680
  have eq802 : sKf3 = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ (sKf3 ◇ sK1)))) := superpose eq572 eq791 -- forward demodulation 791,572
  have eq808 : sKf3 = (sK1 ◇ (sKf3 ◇ sKf6)) := superpose eq616 eq802 -- forward demodulation 802,616
  have eq814 : sK1 = (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sKf3 ◇ sKf3)))) := superpose eq808 eq46 -- superposition 46,808
  have eq830 : sK1 = (sKf3 ◇ sKf6) := superpose eq616 eq814 -- forward demodulation 814,616
  have eq846 : sKf9 = (sKf3 ◇ (sKf8 ◇ sK1)) := superpose eq830 eq671 -- superposition 671,830
  have eq1138 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ ((X3 ◇ (X4 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X4))) ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ (sKf3 ◇ X3))) := superpose eq572 eq34 -- superposition 34,572
  have eq1169 (X0 X1 X2 X3 : G) : ((X2 ◇ ((((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ sKf3) ◇ (X3 ◇ X2)) ◇ ((((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ sKf3) ◇ ((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ sKf3)) ◇ X3))) ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ sKf3)) := superpose eq492 eq34 -- superposition 34,492
  have eq1188 (X1 X2 X3 : G) : ((X2 ◇ ((((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ sKf3) ◇ (X3 ◇ X2)) ◇ ((((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ sKf3) ◇ ((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ sKf3)) ◇ X3))) ◇ X1) = (sKf3 ◇ (X1 ◇ sKf3)) := superpose eq572 eq1169 -- forward demodulation 1169,572
  have eq1219 (X1 X2 X3 X4 : G) : ((X2 ◇ ((X3 ◇ (X4 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X4))) ◇ X1) = (sKf3 ◇ (X1 ◇ (sKf3 ◇ X3))) := superpose eq572 eq1138 -- forward demodulation 1138,572
  have eq1371 (X1 X2 X3 : G) : (sKf3 ◇ (X1 ◇ sKf3)) = ((X2 ◇ ((((sKf3 ◇ (sKf3 ◇ sKf3)) ◇ sKf3) ◇ (X3 ◇ X2)) ◇ (sKf3 ◇ X3))) ◇ X1) := superpose eq572 eq1188 -- forward demodulation 1188,572
  have eq1402 (X1 X2 X3 X4 : G) : (sKf3 ◇ (X1 ◇ (sKf3 ◇ X3))) = ((X2 ◇ ((X3 ◇ (X4 ◇ X2)) ◇ (sKf3 ◇ X4))) ◇ X1) := superpose eq572 eq1219 -- forward demodulation 1219,572
  have eq1545 (X1 X2 X3 : G) : (sKf3 ◇ (X1 ◇ sKf3)) = ((X2 ◇ ((((sKf3 ◇ sKf3) ◇ sKf3) ◇ (X3 ◇ X2)) ◇ (sKf3 ◇ X3))) ◇ X1) := superpose eq572 eq1371 -- forward demodulation 1371,572
  have eq1687 (X1 : G) : (sKf3 ◇ (X1 ◇ sKf3)) = (sKf3 ◇ (X1 ◇ (sKf3 ◇ ((sKf3 ◇ sKf3) ◇ sKf3)))) := superpose eq1402 eq1545 -- forward demodulation 1545,1402
  have eq1787 (X1 : G) : (sKf3 ◇ (X1 ◇ sKf3)) = (sKf3 ◇ (X1 ◇ (sKf3 ◇ (sKf3 ◇ sKf3)))) := superpose eq572 eq1687 -- forward demodulation 1687,572
  have eq1841 (X1 : G) : (sKf3 ◇ X1) = (sKf3 ◇ (X1 ◇ sKf3)) := superpose eq616 eq1787 -- forward demodulation 1787,616
  have eq1937 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (sKf3 ◇ (X0 ◇ ((X1 ◇ ((sKf3 ◇ (X2 ◇ X1)) ◇ ((sKf3 ◇ sKf3) ◇ X2))) ◇ sKf3)))) = X0 := superpose eq1841 eq34 -- superposition 34,1841
  have eq1952 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (sKf3 ◇ (X0 ◇ ((X1 ◇ ((sKf3 ◇ (X2 ◇ X1)) ◇ (sKf3 ◇ X2))) ◇ sKf3)))) = X0 := superpose eq572 eq1937 -- forward demodulation 1937,572
  have eq1971 (X0 X3 : G) : ((X3 ◇ X3) ◇ (sKf3 ◇ (X0 ◇ (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ sKf3)))))) = X0 := superpose eq1402 eq1952 -- forward demodulation 1952,1402
  have eq1984 (X0 X3 : G) : ((X3 ◇ X3) ◇ ((sKf3 ◇ sKf3) ◇ X0)) = X0 := superpose eq616 eq1971 -- forward demodulation 1971,616
  have eq1991 (X0 X3 : G) : ((X3 ◇ X3) ◇ (sKf3 ◇ X0)) = X0 := superpose eq572 eq1984 -- forward demodulation 1984,572
  have eq1995 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq572 eq1991 -- forward demodulation 1991,572
  have eq1997 (X0 : G) : (sK0 ◇ ((X0 ◇ sKf4) ◇ ((X0 ◇ X0) ◇ sKf3))) = (sKf3 ◇ X0) := superpose eq38 eq1995 -- superposition 1995,38
  have eq2026 : (sKf8 ◇ sK1) = (sKf3 ◇ sKf9) := superpose eq846 eq1995 -- superposition 1995,846
  have eq2027 (X0 : G) : (X0 ◇ sKf3) = (sKf3 ◇ (sKf3 ◇ X0)) := superpose eq1841 eq1995 -- superposition 1995,1841
  have eq2091 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq1995 eq2027 -- forward demodulation 2027,1995
  have eq2120 (X0 : G) : (sKf3 ◇ X0) = (sK0 ◇ ((X0 ◇ sKf4) ◇ (sKf3 ◇ sKf3))) := superpose eq572 eq1997 -- forward demodulation 1997,572
  have eq2150 (X0 : G) : (sKf3 ◇ X0) = (sK0 ◇ ((X0 ◇ sKf4) ◇ sKf3)) := superpose eq572 eq2120 -- forward demodulation 2120,572
  have eq2167 (X0 : G) : (sKf3 ◇ X0) = (sK0 ◇ (X0 ◇ sKf4)) := superpose eq2091 eq2150 -- forward demodulation 2150,2091
  have eq2328 (X0 X1 : G) : (sKf3 ◇ (sKf3 ◇ ((X1 ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)))) = X1 := superpose eq2091 eq23 -- superposition 23,2091
  have eq2402 (X0 X1 : G) : ((X1 ◇ X0) ◇ ((X1 ◇ X1) ◇ X0)) = X1 := superpose eq1995 eq2328 -- forward demodulation 2328,1995
  have eq2440 (X0 X1 : G) : ((X1 ◇ X0) ◇ (sKf3 ◇ X0)) = X1 := superpose eq572 eq2402 -- forward demodulation 2402,572
  have eq3577 : sKf4 = (sKf5 ◇ (sKf3 ◇ sK2)) := superpose eq13 eq2440 -- superposition 2440,13
  have eq3649 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ (X0 ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ sKf3)))) := superpose eq2440 eq23 -- superposition 23,2440
  have eq3711 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ (X0 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))))) := superpose eq2091 eq3649 -- forward demodulation 3649,2091
  have eq3812 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ (X0 ◇ sKf3))) := superpose eq572 eq3711 -- forward demodulation 3711,572
  have eq3874 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ X0)) := superpose eq2091 eq3812 -- forward demodulation 3812,2091
  have eq4154 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((sKf8 ◇ ((sKf5 ◇ sKf5) ◇ sKf6)) ◇ (sKf5 ◇ ((sKf3 ◇ sKf3) ◇ sK2))) ◇ ((X1 ◇ sKf3) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))))) = X1 := superpose eq109 eq24 -- superposition 24,109
  have eq4490 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((sKf8 ◇ ((sKf5 ◇ sKf5) ◇ sKf6)) ◇ (sKf5 ◇ ((sKf3 ◇ sKf3) ◇ sK2))) ◇ ((X1 ◇ sKf3) ◇ ((X1 ◇ X1) ◇ sKf3)))) = X1 := superpose eq572 eq4154 -- forward demodulation 4154,572
  have eq4810 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((sKf8 ◇ ((sKf5 ◇ sKf5) ◇ sKf6)) ◇ (sKf5 ◇ ((sKf3 ◇ sKf3) ◇ sK2))) ◇ ((X1 ◇ sKf3) ◇ (X1 ◇ X1)))) = X1 := superpose eq2091 eq4490 -- forward demodulation 4490,2091
  have eq5128 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((sKf8 ◇ ((sKf5 ◇ sKf5) ◇ sKf6)) ◇ (sKf5 ◇ ((sKf3 ◇ sKf3) ◇ sK2))) ◇ ((X1 ◇ sKf3) ◇ sKf3))) = X1 := superpose eq572 eq4810 -- forward demodulation 4810,572
  have eq5445 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((sKf8 ◇ ((sKf5 ◇ sKf5) ◇ sKf6)) ◇ (sKf5 ◇ ((sKf3 ◇ sKf3) ◇ sK2))) ◇ (X1 ◇ sKf3))) = X1 := superpose eq2091 eq5128 -- forward demodulation 5128,2091
  have eq5762 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((sKf8 ◇ ((sKf5 ◇ sKf5) ◇ sKf6)) ◇ (sKf5 ◇ ((sKf3 ◇ sKf3) ◇ sK2))) ◇ X1)) = X1 := superpose eq2091 eq5445 -- forward demodulation 5445,2091
  have eq6078 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((sKf8 ◇ ((sKf5 ◇ sKf5) ◇ sKf6)) ◇ (sKf5 ◇ (sKf3 ◇ sK2))) ◇ X1)) = X1 := superpose eq572 eq5762 -- forward demodulation 5762,572
  have eq6383 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((sKf8 ◇ ((sKf5 ◇ sKf5) ◇ sKf6)) ◇ sKf4) ◇ X1)) = X1 := superpose eq3577 eq6078 -- forward demodulation 6078,3577
  have eq6673 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((sKf8 ◇ (sKf3 ◇ sKf6)) ◇ sKf4) ◇ X1)) = X1 := superpose eq572 eq6383 -- forward demodulation 6383,572
  have eq6938 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((sKf8 ◇ sK1) ◇ sKf4) ◇ X1)) = X1 := superpose eq830 eq6673 -- forward demodulation 6673,830
  have eq7140 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((sKf3 ◇ sKf9) ◇ sKf4) ◇ X1)) = X1 := superpose eq2026 eq6938 -- forward demodulation 6938,2026
  have eq7283 (X1 : G) : (sKf3 ◇ (((sKf3 ◇ sKf9) ◇ sKf4) ◇ X1)) = X1 := superpose eq572 eq7140 -- forward demodulation 7140,572
  have eq7381 (X1 : G) : (X1 ◇ ((sKf3 ◇ sKf9) ◇ sKf4)) = X1 := superpose eq3874 eq7283 -- forward demodulation 7283,3874
  have eq7944 : sK0 = (sKf3 ◇ (sKf3 ◇ sKf9)) := superpose eq7381 eq2167 -- superposition 2167,7381
  have eq7969 : sK0 = (sKf9 ◇ sKf3) := superpose eq3874 eq7944 -- forward demodulation 7944,3874
  have eq8040 : sK0 = sKf9 := superpose eq2091 eq7969 -- forward demodulation 7969,2091
  subsumption eq8040 eq22

set_option maxHeartbeats 1500000 in
theorem Equation68189965_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation68189965 G) : Equation42323216 G := by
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
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (X3 ◇ X2)) ◇ ((X2 ◇ X2) ◇ X3)))) = X0 := mod_symm (h ..)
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
  have eq23 (X0 X1 X2 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X2)))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq25 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK1 ◇ ((X1 ◇ sKf3) ◇ (sKf3 ◇ sK1)))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq27 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK0 ◇ ((X1 ◇ sKf4) ◇ ((sK0 ◇ sK0) ◇ sKf3)))) = X1 := superpose eq11 eq6 -- superposition 6,11
  have eq28 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK1 ◇ ((X1 ◇ sKf6) ◇ ((sK1 ◇ sK1) ◇ sKf3)))) = X1 := superpose eq15 eq6 -- superposition 6,15
  have eq30 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf7 ◇ ((X1 ◇ sKf8) ◇ ((sKf7 ◇ sKf7) ◇ sKf5)))) = X1 := superpose eq19 eq6 -- superposition 6,19
  have eq36 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK1 ◇ ((X1 ◇ sKf6) ◇ (sKf3 ◇ sKf3)))) = X1 := superpose eq9 eq28 -- forward demodulation 28,9
  have eq37 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK1 ◇ ((X1 ◇ sKf3) ◇ sKf6))) = X1 := superpose eq15 eq25 -- forward demodulation 25,15
  have eq38 (X0 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ sKf3) ◇ sKf6))) = X0 := superpose eq9 eq37 -- superposition 37,9
  have eq44 (X0 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ sKf6) ◇ (sKf3 ◇ sKf3)))) = X0 := superpose eq9 eq36 -- superposition 36,9
  have eq65 (X0 X1 : G) : (X1 ◇ X1) = (sKf3 ◇ (((X0 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ (X0 ◇ ((((X0 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ ((X0 ◇ sKf6) ◇ (sKf3 ◇ sKf3))) ◇ sK1)))) := superpose eq36 eq23 -- superposition 23,36
  have eq67 (X0 : G) : sKf3 = (sKf3 ◇ (((X0 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ (X0 ◇ ((((X0 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ ((X0 ◇ sKf6) ◇ (sKf3 ◇ sKf3))) ◇ sK1)))) := superpose eq44 eq23 -- superposition 23,44
  have eq76 (X1 : G) : (X1 ◇ X1) = sKf3 := superpose eq67 eq65 -- forward demodulation 65,67
  have eq86 (X0 X1 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ sKf3) ◇ (sKf3 ◇ X0)))) = X1 := superpose eq76 eq23 -- superposition 23,76
  have eq88 (X0 X1 : G) : (X1 ◇ X0) = (sKf3 ◇ (X0 ◇ (sKf3 ◇ ((X0 ◇ X0) ◇ X1)))) := superpose eq76 eq23 -- superposition 23,76
  have eq90 : sKf3 = (sKf3 ◇ (sK1 ◇ (sKf3 ◇ sKf6))) := superpose eq76 eq38 -- superposition 38,76
  have eq105 (X0 X1 : G) : (X1 ◇ X0) = (sKf3 ◇ (X0 ◇ (sKf3 ◇ (sKf3 ◇ X1)))) := superpose eq76 eq88 -- forward demodulation 88,76
  have eq131 : sKf3 = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ (((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf6)) ◇ sK1)))) := superpose eq90 eq23 -- superposition 23,90
  have eq138 : sKf3 = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ (sKf3 ◇ sK1)))) := superpose eq76 eq131 -- forward demodulation 131,76
  have eq142 : sKf3 = (sK1 ◇ (sKf3 ◇ sKf6)) := superpose eq105 eq138 -- forward demodulation 138,105
  have eq147 : sK1 = (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ ((sKf6 ◇ sKf6) ◇ sKf3)))) := superpose eq142 eq23 -- superposition 23,142
  have eq154 : sK1 = (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sKf3 ◇ sKf3)))) := superpose eq76 eq147 -- forward demodulation 147,76
  have eq158 : sK1 = (sKf3 ◇ sKf6) := superpose eq105 eq154 -- forward demodulation 154,105
  have eq164 : sKf3 = (sKf3 ◇ (sK1 ◇ (sK1 ◇ (sKf3 ◇ sKf3)))) := superpose eq158 eq44 -- superposition 44,158
  have eq171 : sKf3 = (sKf3 ◇ (sK1 ◇ (sK1 ◇ sKf3))) := superpose eq76 eq164 -- forward demodulation 164,76
  have eq189 : sKf3 = (sKf3 ◇ ((sK1 ◇ sKf3) ◇ (sKf3 ◇ (((sK1 ◇ sKf3) ◇ (sK1 ◇ sKf3)) ◇ sK1)))) := superpose eq171 eq23 -- superposition 23,171
  have eq190 (X0 : G) : sKf3 = ((X0 ◇ X0) ◇ ((sK1 ◇ sKf3) ◇ (sKf3 ◇ (((sK1 ◇ sKf3) ◇ (sK1 ◇ sKf3)) ◇ sK1)))) := superpose eq171 eq6 -- superposition 6,171
  have eq195 (X0 : G) : sKf3 = ((X0 ◇ X0) ◇ ((sK1 ◇ sKf3) ◇ (sKf3 ◇ (sKf3 ◇ sK1)))) := superpose eq76 eq190 -- forward demodulation 190,76
  have eq196 : sKf3 = (sKf3 ◇ ((sK1 ◇ sKf3) ◇ (sKf3 ◇ (sKf3 ◇ sK1)))) := superpose eq76 eq189 -- forward demodulation 189,76
  have eq199 (X0 : G) : sKf3 = ((X0 ◇ X0) ◇ ((sK1 ◇ sKf3) ◇ (sKf3 ◇ sKf6))) := superpose eq15 eq195 -- forward demodulation 195,15
  have eq200 : sKf3 = (sK1 ◇ (sK1 ◇ sKf3)) := superpose eq105 eq196 -- forward demodulation 196,105
  have eq202 (X0 : G) : sKf3 = ((X0 ◇ X0) ◇ ((sK1 ◇ sKf3) ◇ sK1)) := superpose eq158 eq199 -- forward demodulation 199,158
  have eq203 : sKf3 = (sKf3 ◇ ((sK1 ◇ sKf3) ◇ sK1)) := superpose eq76 eq202 -- forward demodulation 202,76
  have eq205 : sK1 = (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ ((sKf3 ◇ sKf3) ◇ sK1)))) := superpose eq200 eq23 -- superposition 23,200
  have eq212 : sK1 = (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ sK1)))) := superpose eq76 eq205 -- forward demodulation 205,76
  have eq216 : sK1 = (sK1 ◇ sKf3) := superpose eq105 eq212 -- forward demodulation 212,105
  have eq238 (X0 : G) : (sKf3 ◇ (((sK1 ◇ sKf3) ◇ sK1) ◇ ((X0 ◇ sKf3) ◇ ((((sK1 ◇ sKf3) ◇ sK1) ◇ ((sK1 ◇ sKf3) ◇ sK1)) ◇ sKf3)))) = X0 := superpose eq203 eq23 -- superposition 23,203
  have eq241 (X0 : G) : (sKf3 ◇ (((sK1 ◇ sKf3) ◇ sK1) ◇ ((X0 ◇ sKf3) ◇ (sKf3 ◇ sKf3)))) = X0 := superpose eq76 eq238 -- forward demodulation 238,76
  have eq246 (X0 : G) : (sKf3 ◇ (((sK1 ◇ sKf3) ◇ sK1) ◇ ((X0 ◇ sKf3) ◇ sKf3))) = X0 := superpose eq76 eq241 -- forward demodulation 241,76
  have eq250 (X0 : G) : (sKf3 ◇ ((sK1 ◇ sK1) ◇ ((X0 ◇ sKf3) ◇ sKf3))) = X0 := superpose eq216 eq246 -- forward demodulation 246,216
  have eq254 (X0 : G) : (sKf3 ◇ (sKf3 ◇ ((X0 ◇ sKf3) ◇ sKf3))) = X0 := superpose eq9 eq250 -- forward demodulation 250,9
  have eq608 (X0 : G) : (sKf3 ◇ (sK0 ◇ ((X0 ◇ sKf3) ◇ sKf4))) = X0 := superpose eq11 eq86 -- superposition 86,11
  have eq637 : sKf3 = (sKf3 ◇ (sK0 ◇ (sKf3 ◇ sKf4))) := superpose eq76 eq608 -- superposition 608,76
  have eq656 : sKf3 = (sKf3 ◇ ((sKf3 ◇ sKf4) ◇ (sKf3 ◇ (((sKf3 ◇ sKf4) ◇ (sKf3 ◇ sKf4)) ◇ sK0)))) := superpose eq637 eq23 -- superposition 23,637
  have eq663 : sKf3 = (sKf3 ◇ ((sKf3 ◇ sKf4) ◇ (sKf3 ◇ (sKf3 ◇ sK0)))) := superpose eq76 eq656 -- forward demodulation 656,76
  have eq667 : sKf3 = (sK0 ◇ (sKf3 ◇ sKf4)) := superpose eq105 eq663 -- forward demodulation 663,105
  have eq672 : sK0 = (sKf3 ◇ (sKf4 ◇ (sKf3 ◇ ((sKf4 ◇ sKf4) ◇ sKf3)))) := superpose eq667 eq23 -- superposition 23,667
  have eq679 : sK0 = (sKf3 ◇ (sKf4 ◇ (sKf3 ◇ (sKf3 ◇ sKf3)))) := superpose eq76 eq672 -- forward demodulation 672,76
  have eq683 : sK0 = (sKf3 ◇ sKf4) := superpose eq105 eq679 -- forward demodulation 679,105
  have eq1257 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK0 ◇ ((X1 ◇ sKf4) ◇ (sKf3 ◇ sKf3)))) = X1 := superpose eq76 eq27 -- superposition 27,76
  have eq1260 (X0 X1 : G) : (X1 ◇ X1) = (sKf3 ◇ (((X0 ◇ sKf4) ◇ ((sK0 ◇ sK0) ◇ sKf3)) ◇ (X0 ◇ ((((X0 ◇ sKf4) ◇ ((sK0 ◇ sK0) ◇ sKf3)) ◇ ((X0 ◇ sKf4) ◇ ((sK0 ◇ sK0) ◇ sKf3))) ◇ sK0)))) := superpose eq27 eq23 -- superposition 23,27
  have eq1267 (X0 X1 : G) : (X1 ◇ X1) = (sKf3 ◇ (((X0 ◇ sKf4) ◇ ((sK0 ◇ sK0) ◇ sKf3)) ◇ (X0 ◇ (sKf3 ◇ sK0)))) := superpose eq76 eq1260 -- forward demodulation 1260,76
  have eq1270 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK0 ◇ ((X1 ◇ sKf4) ◇ sKf3))) = X1 := superpose eq76 eq1257 -- forward demodulation 1257,76
  have eq1276 (X0 X1 : G) : (X1 ◇ X1) = (sKf3 ◇ (((X0 ◇ sKf4) ◇ ((sK0 ◇ sK0) ◇ sKf3)) ◇ (X0 ◇ sKf4))) := superpose eq11 eq1267 -- forward demodulation 1267,11
  have eq1279 (X1 : G) : (sKf3 ◇ (sK0 ◇ ((X1 ◇ sKf4) ◇ sKf3))) = X1 := superpose eq76 eq1270 -- forward demodulation 1270,76
  have eq1285 (X0 X1 : G) : (X1 ◇ X1) = (sKf3 ◇ (((X0 ◇ sKf4) ◇ (sKf3 ◇ sKf3)) ◇ (X0 ◇ sKf4))) := superpose eq76 eq1276 -- forward demodulation 1276,76
  have eq1292 (X0 X1 : G) : (X1 ◇ X1) = (sKf3 ◇ (((X0 ◇ sKf4) ◇ sKf3) ◇ (X0 ◇ sKf4))) := superpose eq76 eq1285 -- forward demodulation 1285,76
  have eq1297 (X0 : G) : sKf3 = (sKf3 ◇ (((X0 ◇ sKf4) ◇ sKf3) ◇ (X0 ◇ sKf4))) := superpose eq76 eq1292 -- forward demodulation 1292,76
  have eq2256 (X0 : G) : sKf3 = (sKf3 ◇ ((X0 ◇ sKf4) ◇ (sKf3 ◇ (((X0 ◇ sKf4) ◇ (X0 ◇ sKf4)) ◇ ((X0 ◇ sKf4) ◇ sKf3))))) := superpose eq1297 eq23 -- superposition 23,1297
  have eq2263 (X0 : G) : sKf3 = (sKf3 ◇ ((X0 ◇ sKf4) ◇ (sKf3 ◇ (sKf3 ◇ ((X0 ◇ sKf4) ◇ sKf3))))) := superpose eq76 eq2256 -- forward demodulation 2256,76
  have eq2272 (X0 : G) : sKf3 = (((X0 ◇ sKf4) ◇ sKf3) ◇ (X0 ◇ sKf4)) := superpose eq105 eq2263 -- forward demodulation 2263,105
  have eq2280 (X0 : G) : ((X0 ◇ sKf4) ◇ sKf3) = (sKf3 ◇ (sKf4 ◇ (sKf3 ◇ ((sKf4 ◇ sKf4) ◇ X0)))) := superpose eq2272 eq23 -- superposition 23,2272
  have eq2287 (X0 : G) : ((X0 ◇ sKf4) ◇ sKf3) = (sKf3 ◇ (sKf4 ◇ (sKf3 ◇ (sKf3 ◇ X0)))) := superpose eq76 eq2280 -- forward demodulation 2280,76
  have eq2293 (X0 : G) : (X0 ◇ sKf4) = ((X0 ◇ sKf4) ◇ sKf3) := superpose eq105 eq2287 -- forward demodulation 2287,105
  have eq2357 (X0 : G) : (sKf3 ◇ (sK0 ◇ (X0 ◇ sKf4))) = X0 := superpose eq2293 eq1279 -- superposition 1279,2293
  have eq2383 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq2357 eq608 -- superposition 608,2357
  have eq2423 (X0 X1 : G) : (sKf3 ◇ (sKf3 ◇ ((X1 ◇ X0) ◇ ((sKf3 ◇ sKf3) ◇ X0)))) = X1 := superpose eq2383 eq23 -- superposition 23,2383
  have eq2427 (X0 : G) : (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf3))) = X0 := superpose eq2383 eq254 -- superposition 254,2383
  have eq2493 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq2383 eq2427 -- forward demodulation 2427,2383
  have eq2495 (X0 X1 : G) : (sKf3 ◇ (sKf3 ◇ ((X1 ◇ X0) ◇ (sKf3 ◇ X0)))) = X1 := superpose eq76 eq2423 -- forward demodulation 2423,76
  have eq2505 (X0 X1 : G) : ((X1 ◇ X0) ◇ (sKf3 ◇ X0)) = X1 := superpose eq2493 eq2495 -- forward demodulation 2495,2493
  have eq3267 : sKf4 = (sKf5 ◇ (sKf3 ◇ sK2)) := superpose eq13 eq2505 -- superposition 2505,13
  have eq3274 : sKf6 = (sKf7 ◇ (sKf3 ◇ sK2)) := superpose eq17 eq2505 -- superposition 2505,17
  have eq3369 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ (X0 ◇ ((X1 ◇ X1) ◇ sKf3)))) := superpose eq2505 eq23 -- superposition 23,2505
  have eq3385 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ (X0 ◇ (X1 ◇ X1)))) := superpose eq2383 eq3369 -- forward demodulation 3369,2383
  have eq3503 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ (X0 ◇ sKf3))) := superpose eq76 eq3385 -- forward demodulation 3385,76
  have eq3559 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ X0)) := superpose eq2383 eq3503 -- forward demodulation 3503,2383
  have eq3743 : (sKf3 ◇ sKf4) = ((sKf3 ◇ sK2) ◇ sKf5) := superpose eq3267 eq3559 -- superposition 3559,3267
  have eq3749 : (sKf3 ◇ sKf6) = ((sKf3 ◇ sK2) ◇ sKf7) := superpose eq3274 eq3559 -- superposition 3559,3274
  have eq4007 : sK1 = ((sKf3 ◇ sK2) ◇ sKf7) := superpose eq158 eq3749 -- forward demodulation 3749,158
  have eq4012 : sK0 = ((sKf3 ◇ sK2) ◇ sKf5) := superpose eq683 eq3743 -- forward demodulation 3743,683
  have eq4291 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ (sKf7 ◇ (sKf9 ◇ ((sKf7 ◇ sKf7) ◇ sKf5)))) := superpose eq21 eq30 -- superposition 30,21
  have eq4310 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ (sKf7 ◇ (sKf9 ◇ (sKf3 ◇ sKf5)))) := superpose eq76 eq4291 -- forward demodulation 4291,76
  have eq4321 : sK1 = (sKf3 ◇ (sKf7 ◇ (sKf9 ◇ (sKf3 ◇ sKf5)))) := superpose eq76 eq4310 -- forward demodulation 4310,76
  have eq4330 : sK1 = ((sKf9 ◇ (sKf3 ◇ sKf5)) ◇ sKf7) := superpose eq3559 eq4321 -- forward demodulation 4321,3559
  have eq4348 : (sKf3 ◇ sK2) = (sK1 ◇ (sKf3 ◇ sKf7)) := superpose eq4007 eq2505 -- superposition 2505,4007
  have eq4404 : (sK1 ◇ (sKf3 ◇ sKf7)) = (sKf9 ◇ (sKf3 ◇ sKf5)) := superpose eq4330 eq2505 -- superposition 2505,4330
  have eq4409 : (sKf3 ◇ sK2) = (sKf9 ◇ (sKf3 ◇ sKf5)) := superpose eq4348 eq4404 -- forward demodulation 4404,4348
  have eq4421 : sKf9 = ((sKf3 ◇ sK2) ◇ (sKf3 ◇ (sKf3 ◇ sKf5))) := superpose eq4409 eq2505 -- superposition 2505,4409
  have eq4426 : sKf9 = ((sKf3 ◇ sK2) ◇ (sKf5 ◇ sKf3)) := superpose eq3559 eq4421 -- forward demodulation 4421,3559
  have eq4432 : sKf9 = ((sKf3 ◇ sK2) ◇ sKf5) := superpose eq2383 eq4426 -- forward demodulation 4426,2383
  have eq4437 : sK0 = sKf9 := superpose eq4012 eq4432 -- forward demodulation 4432,4012
  subsumption eq4437 eq22

set_option maxHeartbeats 1500000 in
theorem Equation68189996_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation68189996 G) : Equation42323216 G := by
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
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ (X3 ◇ X2)) ◇ ((X3 ◇ X3) ◇ X3)))) = X0 := mod_symm (h ..)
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
  have eq23 (X0 X1 X2 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X2)))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq25 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK1 ◇ ((X1 ◇ sKf3) ◇ (sKf3 ◇ sK1)))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq26 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf8 ◇ ((X1 ◇ sKf9) ◇ ((sK1 ◇ sK1) ◇ sK1)))) = X1 := superpose eq21 eq6 -- superposition 6,21
  have eq33 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ (sK1 ◇ X1)) ◇ (sKf3 ◇ sK1)))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq35 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ (sK1 ◇ X1)) ◇ sKf6))) = X2 := superpose eq15 eq33 -- forward demodulation 33,15
  have eq36 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf8 ◇ ((X1 ◇ sKf9) ◇ (sKf3 ◇ sK1)))) = X1 := superpose eq9 eq26 -- forward demodulation 26,9
  have eq37 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK1 ◇ ((X1 ◇ sKf3) ◇ sKf6))) = X1 := superpose eq15 eq25 -- forward demodulation 25,15
  have eq38 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf8 ◇ ((X1 ◇ sKf9) ◇ sKf6))) = X1 := superpose eq15 eq36 -- forward demodulation 36,15
  have eq39 (X0 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ sKf3) ◇ sKf6))) = X0 := superpose eq9 eq37 -- superposition 37,9
  have eq49 (X0 : G) : (sKf3 ◇ (sKf8 ◇ ((X0 ◇ sKf9) ◇ sKf6))) = X0 := superpose eq9 eq38 -- superposition 38,9
  have eq55 (X0 X1 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ (sK1 ◇ X0)) ◇ sKf6))) = X1 := superpose eq9 eq35 -- superposition 35,9
  have eq68 (X0 X1 : G) : (X1 ◇ X1) = (sKf3 ◇ (((X0 ◇ sKf3) ◇ sKf6) ◇ (X0 ◇ sKf6))) := superpose eq37 eq55 -- superposition 55,37
  have eq71 (X0 : G) : sKf3 = (sKf3 ◇ (((X0 ◇ sKf3) ◇ sKf6) ◇ (X0 ◇ sKf6))) := superpose eq39 eq55 -- superposition 55,39
  have eq79 (X1 : G) : (X1 ◇ X1) = sKf3 := superpose eq71 eq68 -- forward demodulation 68,71
  have eq87 (X0 X1 X2 : G) : (X2 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ (sKf3 ◇ ((X2 ◇ X2) ◇ X2)))) := superpose eq79 eq6 -- superposition 6,79
  have eq88 (X0 : G) : (sK1 ◇ X0) = (sKf3 ◇ (X0 ◇ (sKf3 ◇ sKf6))) := superpose eq79 eq55 -- superposition 55,79
  have eq90 : sKf3 = (sKf3 ◇ (sK1 ◇ (sKf3 ◇ sKf6))) := superpose eq79 eq39 -- superposition 39,79
  have eq99 (X0 X1 X2 : G) : (X2 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ (sKf3 ◇ (sKf3 ◇ X2)))) := superpose eq79 eq87 -- forward demodulation 87,79
  have eq102 (X1 X2 : G) : (X2 ◇ X1) = (sKf3 ◇ (X1 ◇ (sKf3 ◇ (sKf3 ◇ X2)))) := superpose eq79 eq99 -- forward demodulation 99,79
  have eq103 : sKf3 = (sKf3 ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf6))) := superpose eq90 eq55 -- superposition 55,90
  have eq106 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((sK1 ◇ (sKf3 ◇ sKf6)) ◇ ((X1 ◇ sKf3) ◇ ((sKf3 ◇ sKf3) ◇ sKf3)))) = X1 := superpose eq90 eq6 -- superposition 6,90
  have eq107 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((sK1 ◇ (sKf3 ◇ sKf6)) ◇ ((X1 ◇ sKf3) ◇ (sKf3 ◇ sKf3)))) = X1 := superpose eq79 eq106 -- forward demodulation 106,79
  have eq110 : sKf3 = (sK1 ◇ (sKf3 ◇ sKf6)) := superpose eq88 eq103 -- forward demodulation 103,88
  have eq111 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((sK1 ◇ (sKf3 ◇ sKf6)) ◇ ((X1 ◇ sKf3) ◇ sKf3))) = X1 := superpose eq79 eq107 -- forward demodulation 107,79
  have eq114 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf3 ◇ ((X1 ◇ sKf3) ◇ sKf3))) = X1 := superpose eq110 eq111 -- forward demodulation 111,110
  have eq116 (X1 : G) : (sKf3 ◇ (sKf3 ◇ ((X1 ◇ sKf3) ◇ sKf3))) = X1 := superpose eq79 eq114 -- forward demodulation 114,79
  have eq184 (X0 X1 : G) : sKf3 = ((X0 ◇ X0) ◇ ((X1 ◇ sKf6) ◇ (sKf3 ◇ ((((X1 ◇ sKf3) ◇ sKf6) ◇ ((X1 ◇ sKf3) ◇ sKf6)) ◇ ((X1 ◇ sKf3) ◇ sKf6))))) := superpose eq71 eq6 -- superposition 6,71
  have eq187 (X0 X1 : G) : sKf3 = ((X0 ◇ X0) ◇ ((X1 ◇ sKf6) ◇ (sKf3 ◇ (sKf3 ◇ ((X1 ◇ sKf3) ◇ sKf6))))) := superpose eq79 eq184 -- forward demodulation 184,79
  have eq192 (X1 : G) : sKf3 = (sKf3 ◇ ((X1 ◇ sKf6) ◇ (sKf3 ◇ (sKf3 ◇ ((X1 ◇ sKf3) ◇ sKf6))))) := superpose eq79 eq187 -- forward demodulation 187,79
  have eq194 (X1 : G) : sKf3 = (((X1 ◇ sKf3) ◇ sKf6) ◇ (X1 ◇ sKf6)) := superpose eq102 eq192 -- forward demodulation 192,102
  have eq256 (X0 X1 : G) : ((X1 ◇ sKf3) ◇ sKf6) = ((X0 ◇ X0) ◇ (sKf6 ◇ (sKf3 ◇ ((X1 ◇ X1) ◇ X1)))) := superpose eq194 eq6 -- superposition 6,194
  have eq265 (X0 X1 : G) : ((X1 ◇ sKf3) ◇ sKf6) = ((X0 ◇ X0) ◇ (sKf6 ◇ (sKf3 ◇ (sKf3 ◇ X1)))) := superpose eq79 eq256 -- forward demodulation 256,79
  have eq270 (X1 : G) : ((X1 ◇ sKf3) ◇ sKf6) = (sKf3 ◇ (sKf6 ◇ (sKf3 ◇ (sKf3 ◇ X1)))) := superpose eq79 eq265 -- forward demodulation 265,79
  have eq271 (X1 : G) : (X1 ◇ sKf6) = ((X1 ◇ sKf3) ◇ sKf6) := superpose eq102 eq270 -- forward demodulation 270,102
  have eq289 (X0 : G) : (sKf3 ◇ (sK1 ◇ (X0 ◇ sKf6))) = X0 := superpose eq271 eq39 -- superposition 39,271
  have eq329 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq289 eq39 -- superposition 39,289
  have eq363 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (sKf3 ◇ ((X2 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) = X2 := superpose eq329 eq6 -- superposition 6,329
  have eq364 (X0 : G) : (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf3))) = X0 := superpose eq329 eq116 -- superposition 116,329
  have eq380 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq329 eq364 -- forward demodulation 364,329
  have eq381 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (sKf3 ◇ ((X2 ◇ X0) ◇ (sKf3 ◇ X0)))) = X2 := superpose eq79 eq363 -- forward demodulation 363,79
  have eq389 (X0 X2 : G) : (sKf3 ◇ (sKf3 ◇ ((X2 ◇ X0) ◇ (sKf3 ◇ X0)))) = X2 := superpose eq79 eq381 -- forward demodulation 381,79
  have eq392 (X0 X2 : G) : ((X2 ◇ X0) ◇ (sKf3 ◇ X0)) = X2 := superpose eq380 eq389 -- forward demodulation 389,380
  have eq440 (X0 : G) : (sKf3 ◇ (sK0 ◇ ((X0 ◇ sKf4) ◇ ((sKf3 ◇ sKf3) ◇ sKf3)))) = X0 := superpose eq11 eq23 -- superposition 23,11
  have eq511 (X0 : G) : (sKf3 ◇ (sK0 ◇ ((X0 ◇ sKf4) ◇ (sKf3 ◇ sKf3)))) = X0 := superpose eq329 eq440 -- forward demodulation 440,329
  have eq560 (X0 : G) : (sKf3 ◇ (sK0 ◇ ((X0 ◇ sKf4) ◇ sKf3))) = X0 := superpose eq79 eq511 -- forward demodulation 511,79
  have eq596 (X0 : G) : (sKf3 ◇ (sK0 ◇ (X0 ◇ sKf4))) = X0 := superpose eq329 eq560 -- forward demodulation 560,329
  have eq637 : sK0 = (sKf3 ◇ sKf4) := superpose eq11 eq380 -- superposition 380,11
  have eq773 (X0 : G) : (sKf3 ◇ X0) = (sK0 ◇ (X0 ◇ sKf4)) := superpose eq596 eq380 -- superposition 380,596
  have eq838 (X0 X1 : G) : ((X1 ◇ (sKf3 ◇ X0)) ◇ X0) = X1 := superpose eq380 eq392 -- superposition 392,380
  have eq855 (X0 : G) : ((X0 ◇ sK0) ◇ sKf4) = X0 := superpose eq11 eq392 -- superposition 392,11
  have eq857 (X0 : G) : ((X0 ◇ sKf4) ◇ sK0) = X0 := superpose eq637 eq392 -- superposition 392,637
  have eq869 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ (X0 ◇ ((sKf3 ◇ sKf3) ◇ sKf3)))) := superpose eq392 eq23 -- superposition 23,392
  have eq883 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ (X0 ◇ (sKf3 ◇ sKf3)))) := superpose eq329 eq869 -- forward demodulation 869,329
  have eq922 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ (X0 ◇ sKf3))) := superpose eq79 eq883 -- forward demodulation 883,79
  have eq938 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ X0)) := superpose eq329 eq922 -- forward demodulation 922,329
  have eq1282 (X0 : G) : sK0 = ((sKf3 ◇ X0) ◇ (sKf3 ◇ (X0 ◇ sKf4))) := superpose eq773 eq392 -- superposition 392,773
  have eq1287 (X0 : G) : sK0 = ((sKf3 ◇ X0) ◇ (sKf4 ◇ X0)) := superpose eq938 eq1282 -- forward demodulation 1282,938
  have eq1363 (X0 X1 X2 : G) : (X0 ◇ (sKf3 ◇ (X2 ◇ X1))) = (sKf3 ◇ (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X2)))) := superpose eq838 eq23 -- superposition 23,838
  have eq1387 (X0 : G) : (X0 ◇ (sKf3 ◇ sKf9)) = (sKf3 ◇ (sKf8 ◇ (X0 ◇ sKf6))) := superpose eq838 eq49 -- superposition 49,838
  have eq1390 (X0 : G) : (X0 ◇ (sKf3 ◇ sKf9)) = ((X0 ◇ sKf6) ◇ sKf8) := superpose eq938 eq1387 -- forward demodulation 1387,938
  have eq1409 (X0 X1 X2 : G) : (X0 ◇ (sKf3 ◇ (X2 ◇ X1))) = ((X0 ◇ ((X2 ◇ X2) ◇ X2)) ◇ X1) := superpose eq938 eq1363 -- forward demodulation 1363,938
  have eq1456 (X0 X1 X2 : G) : (X0 ◇ (sKf3 ◇ (X2 ◇ X1))) = ((X0 ◇ (sKf3 ◇ X2)) ◇ X1) := superpose eq79 eq1409 -- forward demodulation 1409,79
  have eq1479 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ X2)) = ((X0 ◇ (sKf3 ◇ X2)) ◇ X1) := superpose eq938 eq1456 -- forward demodulation 1456,938
  have eq1497 (X0 X1 : G) : (sKf3 ◇ X0) = ((sKf3 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq392 eq938 -- superposition 938,392
  have eq1501 (X0 : G) : (sKf3 ◇ X0) = (sKf4 ◇ (X0 ◇ sK0)) := superpose eq855 eq938 -- superposition 938,855
  have eq1537 : (sKf3 ◇ sKf5) = (sK2 ◇ sKf4) := superpose eq13 eq938 -- superposition 938,13
  have eq1538 : (sKf3 ◇ sKf8) = (sKf7 ◇ sKf5) := superpose eq19 eq938 -- superposition 938,19
  have eq1731 : sK2 = ((sKf3 ◇ sKf5) ◇ sK0) := superpose eq1537 eq857 -- superposition 857,1537
  have eq1856 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK0 ◇ ((X1 ◇ sK2) ◇ (((sKf3 ◇ sKf5) ◇ (sKf3 ◇ sKf5)) ◇ (sKf3 ◇ sKf5))))) = X1 := superpose eq1731 eq6 -- superposition 6,1731
  have eq1857 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK0 ◇ ((X1 ◇ sK2) ◇ ((sKf3 ◇ sKf5) ◇ ((sKf3 ◇ sKf5) ◇ sKf5))))) = X1 := superpose eq1479 eq1856 -- forward demodulation 1856,1479
  have eq1860 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK0 ◇ ((X1 ◇ sK2) ◇ (sKf3 ◇ (sKf3 ◇ sKf5))))) = X1 := superpose eq1497 eq1857 -- forward demodulation 1857,1497
  have eq1862 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK0 ◇ ((X1 ◇ sK2) ◇ (sKf5 ◇ sKf3)))) = X1 := superpose eq938 eq1860 -- forward demodulation 1860,938
  have eq1864 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sK0 ◇ ((X1 ◇ sK2) ◇ sKf5))) = X1 := superpose eq329 eq1862 -- forward demodulation 1862,329
  have eq1866 (X1 : G) : (sKf3 ◇ (sK0 ◇ ((X1 ◇ sK2) ◇ sKf5))) = X1 := superpose eq79 eq1864 -- forward demodulation 1864,79
  have eq1868 (X1 : G) : (((X1 ◇ sK2) ◇ sKf5) ◇ sK0) = X1 := superpose eq938 eq1866 -- forward demodulation 1866,938
  have eq2628 : sKf6 = ((sKf7 ◇ sKf5) ◇ sK0) := superpose eq17 eq1868 -- superposition 1868,17
  have eq2643 : sKf6 = ((sKf3 ◇ sKf8) ◇ sK0) := superpose eq1538 eq2628 -- forward demodulation 2628,1538
  have eq2654 : (sKf3 ◇ (sKf3 ◇ sKf8)) = (sKf4 ◇ sKf6) := superpose eq2643 eq1501 -- superposition 1501,2643
  have eq2666 : (sKf8 ◇ sKf3) = (sKf4 ◇ sKf6) := superpose eq938 eq2654 -- forward demodulation 2654,938
  have eq2670 : sKf8 = (sKf4 ◇ sKf6) := superpose eq329 eq2666 -- forward demodulation 2666,329
  have eq2683 : sK0 = ((sKf3 ◇ sKf6) ◇ sKf8) := superpose eq2670 eq1287 -- superposition 1287,2670
  have eq2700 : sK0 = (sKf3 ◇ (sKf3 ◇ sKf9)) := superpose eq1390 eq2683 -- forward demodulation 2683,1390
  have eq2705 : sK0 = (sKf9 ◇ sKf3) := superpose eq938 eq2700 -- forward demodulation 2700,938
  have eq2709 : sK0 = sKf9 := superpose eq329 eq2705 -- forward demodulation 2705,329
  subsumption eq2709 eq22

set_option maxHeartbeats 1500000 in
theorem Equation68653446_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation68653446 G) : Equation42323216 G := by
  have h11 : Equation11 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)))) = X0 := mod_symm (h ..)
    have eq7 : sK0 ≠ (sK0 ◇ (sK1 ◇ sK1)) := mod_symm nh
    have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (X0 ◇ (X2 ◇ X2))) ◇ ((X4 ◇ ((X0 ◇ ((X4 ◇ X5) ◇ X4)) ◇ (X5 ◇ X4))) ◇ (X2 ◇ X2))))) = X3 := superpose eq6 eq6 -- superposition 6,6
    have eq9 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2))) ◇ ((X4 ◇ X0) ◇ ((X2 ◇ ((X0 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2))) ◇ (X2 ◇ ((X0 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2))))))) = X4 := superpose eq6 eq6 -- superposition 6,6
    have eq11 (X0 X1 X2 X3 : G) : ((((X0 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) ◇ X2) ◇ ((X0 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2))) = ((X1 ◇ X1) ◇ (((X0 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
    have eq24 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) ◇ X1)) = ((X4 ◇ X4) ◇ (((X1 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) ◇ X1)) := superpose eq11 eq11 -- superposition 11,11
    have eq116 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X5 ◇ X5) = ((X4 ◇ X4) ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) ◇ (X1 ◇ X1))) ◇ ((X6 ◇ (((((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) ◇ ((X6 ◇ X7) ◇ X6)) ◇ (X7 ◇ X6))) ◇ (X1 ◇ X1))))) := superpose eq24 eq8 -- superposition 8,24
    have eq123 (X0 X5 : G) : (X0 ◇ X0) = (X5 ◇ X5) := superpose eq8 eq116 -- forward demodulation 116,8
    have eq222 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ ((X0 ◇ X0) ◇ X2)) ◇ (X0 ◇ X0)))) = X3 := superpose eq123 eq6 -- superposition 6,123
    have eq236 (X0 X1 X2 X3 : G) : ((X2 ◇ X3) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X3 ◇ X2)))) := superpose eq123 eq6 -- superposition 6,123
    have eq240 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq123 eq7 -- superposition 7,123
    have eq410 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X3 ◇ X3)))) := superpose eq123 eq222 -- superposition 222,123
    have eq591 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X1) = ((X2 ◇ X2) ◇ (X1 ◇ (X0 ◇ X0))) := superpose eq123 eq236 -- superposition 236,123
    have eq593 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X0 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2)))) ◇ (X1 ◇ X1)) = ((X3 ◇ X3) ◇ X0) := superpose eq222 eq236 -- superposition 236,222
    have eq647 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ X0) = (((X2 ◇ X2) ◇ X0) ◇ (X1 ◇ X1)) := superpose eq410 eq593 -- forward demodulation 593,410
    have eq943 (X0 : G) : sK0 ≠ (sK0 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq591 eq240 -- superposition 240,591
    have eq1135 (X0 X1 : G) : sK0 ≠ (sK0 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq123 eq943 -- superposition 943,123
    have eq4959 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ ((X2 ◇ ((X1 ◇ X3) ◇ X1)) ◇ (X3 ◇ X1))) ◇ ((X4 ◇ X2) ◇ ((X1 ◇ ((X2 ◇ ((X1 ◇ X3) ◇ X1)) ◇ (X3 ◇ X1))) ◇ (X1 ◇ ((X2 ◇ ((X1 ◇ X3) ◇ X1)) ◇ (X3 ◇ X1))))))) ◇ (X5 ◇ X5)) = X4 := superpose eq647 eq9 -- superposition 9,647
    have eq5201 (X4 X5 : G) : (X4 ◇ (X5 ◇ X5)) = X4 := superpose eq9 eq4959 -- forward demodulation 4959,9
    have eq5717 : sK0 ≠ sK0 := superpose eq5201 eq1135 -- superposition 1135,5201
    subsumption eq5717 rfl
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := mod_symm (h11 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq12 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ (X0 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X0)))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq13 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (X0 ◇ (X2 ◇ X2))) ◇ ((X4 ◇ ((X0 ◇ ((X4 ◇ X5) ◇ X4)) ◇ (X5 ◇ X4))) ◇ (X2 ◇ X2))))) = X3 := superpose eq7 eq7 -- superposition 7,7
  have eq14 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2))) ◇ ((X4 ◇ X0) ◇ ((X2 ◇ ((X0 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2))) ◇ (X2 ◇ ((X0 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2))))))) = X4 := superpose eq7 eq7 -- superposition 7,7
  have eq16 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (((X2 ◇ X2) ◇ X0) ◇ (X2 ◇ X2))) ◇ X0))) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq19 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ (X1 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X1)))) = X0 := superpose eq8 eq7 -- superposition 7,8
  have eq21 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0))) = X3 := superpose eq8 eq16 -- forward demodulation 16,8
  have eq23 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2))) ◇ (X4 ◇ X0))) = X4 := superpose eq8 eq14 -- forward demodulation 14,8
  have eq24 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (X0 ◇ (X2 ◇ X2))) ◇ (X4 ◇ ((X0 ◇ ((X4 ◇ X5) ◇ X4)) ◇ (X5 ◇ X4)))))) = X3 := superpose eq8 eq13 -- forward demodulation 13,8
  have eq25 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X0 ◇ (X2 ◇ ((X3 ◇ X3) ◇ X0)))) = X2 := superpose eq8 eq12 -- forward demodulation 12,8
  have eq27 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X0) ◇ (X4 ◇ ((X0 ◇ ((X4 ◇ X5) ◇ X4)) ◇ (X5 ◇ X4)))))) = X3 := superpose eq8 eq24 -- forward demodulation 24,8
  have eq33 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = ((X0 ◇ X0) ◇ X0) := superpose eq8 eq19 -- superposition 19,8
  have eq69 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X1)) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq33 eq8 -- superposition 8,33
  have eq78 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq8 eq69 -- forward demodulation 69,8
  have eq88 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq8 eq78 -- forward demodulation 78,8
  have eq101 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq8 eq25 -- superposition 25,8
  have eq254 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq88 eq9 -- superposition 9,88
  have eq328 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((((X0 ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3) ◇ X0) ◇ (X4 ◇ ((((X0 ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3))))) = X4 := superpose eq21 eq23 -- superposition 23,21
  have eq370 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((((X0 ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3) ◇ X0) ◇ (X4 ◇ (((X0 ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3) ◇ ((X0 ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3))))) = X4 := superpose eq8 eq328 -- forward demodulation 328,8
  have eq403 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((((X0 ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3) ◇ X0) ◇ X4)) = X4 := superpose eq8 eq370 -- forward demodulation 370,8
  have eq463 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ ((X5 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X5))) ◇ ((X4 ◇ X0) ◇ ((X5 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X5))) ◇ (X5 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X5))))))))) = X3 := superpose eq25 eq27 -- superposition 27,25
  have eq494 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)))) = X3 := superpose eq23 eq27 -- superposition 27,23
  have eq538 (X0 X3 : G) : ((X3 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X3 := superpose eq101 eq494 -- forward demodulation 494,101
  have eq568 (X0 X3 X4 X5 X6 : G) : ((X3 ◇ X4) ◇ ((X5 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X5))) ◇ ((X4 ◇ X0) ◇ ((X5 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X5))) ◇ (X5 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X5))))))) = X3 := superpose eq101 eq463 -- forward demodulation 463,101
  have eq623 (X0 X3 X4 X5 X6 : G) : ((X3 ◇ X4) ◇ ((X5 ◇ (X0 ◇ ((X6 ◇ X6) ◇ X5))) ◇ (X4 ◇ X0))) = X3 := superpose eq8 eq568 -- forward demodulation 568,8
  have eq947 (X0 X1 X2 : G) : ((X0 ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2) = X0 := superpose eq101 eq21 -- superposition 21,101
  have eq1244 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq538 eq25 -- superposition 25,538
  have eq2739 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ sK1) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK0) ◇ sK2)))) := superpose eq1244 eq254 -- superposition 254,1244
  have eq8422 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X3)) = X1 := superpose eq947 eq403 -- superposition 403,947
  have eq8796 (X0 X1 X2 X3 : G) : (X3 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X3))) = X1 := superpose eq1244 eq8422 -- forward demodulation 8422,1244
  have eq11103 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X4)) ◇ ((X4 ◇ X5) ◇ (X0 ◇ ((X5 ◇ ((X6 ◇ X6) ◇ (X4 ◇ X5))) ◇ (X4 ◇ X5))))))) = X3 := superpose eq623 eq27 -- superposition 27,623
  have eq11151 (X0 X3 X4 X5 X6 : G) : ((X3 ◇ (X0 ◇ X4)) ◇ ((X4 ◇ X5) ◇ (X0 ◇ ((X5 ◇ ((X6 ◇ X6) ◇ (X4 ◇ X5))) ◇ (X4 ◇ X5))))) = X3 := superpose eq101 eq11103 -- forward demodulation 11103,101
  have eq11331 (X0 X3 X4 X5 : G) : ((X3 ◇ (X0 ◇ X4)) ◇ ((X4 ◇ X5) ◇ (X0 ◇ X5))) = X3 := superpose eq947 eq11151 -- forward demodulation 11151,947
  have eq123925 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq11331 eq2739 -- superposition 2739,11331
  subsumption eq123925 eq8796

set_option maxHeartbeats 1500000 in
theorem Equation68653573_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation68653573 G) : Equation42323216 G := by
  have h11 : Equation11 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ ((X3 ◇ X0) ◇ X2)) ◇ (X0 ◇ X3)))) = X0 := mod_symm (h ..)
    have eq7 : sK0 ≠ (sK0 ◇ (sK1 ◇ sK1)) := mod_symm nh
    have eq9 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X0 ◇ ((X3 ◇ X0) ◇ X2)) ◇ (X0 ◇ X3))) ◇ ((X4 ◇ X0) ◇ (X4 ◇ X4)))) = X4 := superpose eq6 eq6 -- superposition 6,6
    have eq10 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = ((X1 ◇ X1) ◇ (((X0 ◇ ((X2 ◇ X0) ◇ (X3 ◇ (X4 ◇ X4)))) ◇ (X0 ◇ X2)) ◇ (X0 ◇ ((X4 ◇ X4) ◇ X3)))) := superpose eq6 eq6 -- superposition 6,6
    have eq27 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ (((X2 ◇ X0) ◇ (X2 ◇ X2)) ◇ (X2 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X3 ◇ ((X0 ◇ ((X4 ◇ X0) ◇ X3)) ◇ (X0 ◇ X4))))))) := superpose eq9 eq10 -- superposition 10,9
    have eq47 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ (((X2 ◇ X0) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X0))) := superpose eq6 eq27 -- forward demodulation 27,6
    have eq52 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X2))) = ((X3 ◇ X3) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X2))) ◇ (X2 ◇ X2))) := superpose eq47 eq47 -- superposition 47,47
    have eq61 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ ((X2 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X2)))) ◇ (X2 ◇ X2)))) = X2 := superpose eq47 eq6 -- superposition 6,47
    have eq79 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X0) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X3 ◇ X3)))) = X3 := superpose eq47 eq6 -- superposition 6,47
    have eq83 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X0))))) := superpose eq47 eq6 -- superposition 6,47
    have eq108 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ (X2 ◇ X2)) ◇ (X1 ◇ X1)) ◇ (X1 ◇ (X2 ◇ X2)))))) := superpose eq47 eq83 -- superposition 83,47
    have eq212 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ (((X3 ◇ (X0 ◇ X0)) ◇ (X3 ◇ X3)) ◇ (X3 ◇ (X0 ◇ X0))))))))) := superpose eq61 eq10 -- superposition 10,61
    have eq227 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq108 eq212 -- forward demodulation 212,108
    have eq366 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X3 ◇ X3)) ◇ (X3 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq108 eq6 -- superposition 6,108
    have eq384 (X0 X2 X3 : G) : (X0 ◇ X0) = ((X2 ◇ X2) ◇ (((X3 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X3 ◇ X3)) ◇ (X3 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq52 eq366 -- forward demodulation 366,52
    have eq396 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq227 eq10 -- superposition 10,227
    have eq399 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) := superpose eq227 eq6 -- superposition 6,227
    have eq416 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq47 eq399 -- forward demodulation 399,47
    have eq419 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq47 eq396 -- forward demodulation 396,47
    have eq420 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq416 eq419 -- forward demodulation 419,416
    have eq450 (X0 X1 X2 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0)))) := superpose eq420 eq108 -- superposition 108,420
    have eq456 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq420 eq47 -- superposition 47,420
    have eq471 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ (((X2 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X2 ◇ X2)) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq420 eq47 -- superposition 47,420
    have eq521 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq384 eq471 -- forward demodulation 471,384
    have eq528 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq420 eq456 -- forward demodulation 456,420
    have eq566 (X0 X1 X2 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (((X2 ◇ X0) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X0))) := superpose eq521 eq47 -- superposition 47,521
    have eq756 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0))))) := superpose eq528 eq83 -- superposition 83,528
    have eq757 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)))) := superpose eq528 eq756 -- forward demodulation 756,528
    have eq798 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq450 eq757 -- forward demodulation 757,450
    have eq810 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq528 eq798 -- forward demodulation 798,528
    have eq978 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ ((X4 ◇ X3) ◇ X2)) ◇ (X3 ◇ X4))) ◇ (X0 ◇ X0))) = X3 := superpose eq810 eq9 -- superposition 9,810
    have eq991 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq810 eq7 -- superposition 7,810
    have eq2783 (X0 X1 X2 X3 X4 X5 : G) : (X5 ◇ X5) = ((X1 ◇ X1) ◇ ((X2 ◇ (((((X3 ◇ X0) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ (((X3 ◇ X0) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X0))) ◇ X2)) ◇ ((((X3 ◇ X0) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X0)) ◇ X4))) ◇ ((X0 ◇ X0) ◇ ((X5 ◇ X5) ◇ (X5 ◇ X5))))) := superpose eq566 eq9 -- superposition 9,566
    have eq2803 (X0 X1 X2 X3 X4 X5 : G) : (X5 ◇ X5) = ((X1 ◇ X1) ◇ ((X2 ◇ (((((X3 ◇ X0) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X0)) ◇ ((X4 ◇ (((X3 ◇ X0) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X0))) ◇ X2)) ◇ ((((X3 ◇ X0) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X0)) ◇ X4))) ◇ ((X5 ◇ X5) ◇ (X5 ◇ X5)))) := superpose eq528 eq2783 -- forward demodulation 2783,528
    have eq2857 (X0 X3 X5 : G) : (X5 ◇ X5) = (((X3 ◇ X0) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X0)) := superpose eq978 eq2803 -- forward demodulation 2803,978
    have eq2913 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X0 ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ X0) := superpose eq79 eq2857 -- superposition 2857,79
    have eq3191 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X0 ◇ (X2 ◇ X2)) ◇ X0) := superpose eq528 eq2913 -- forward demodulation 2913,528
    have eq3686 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ (X5 ◇ X5)) = ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ ((X4 ◇ X3) ◇ X2)) ◇ (X3 ◇ X4))) ◇ ((X0 ◇ X0) ◇ ((X3 ◇ (X5 ◇ X5)) ◇ (X3 ◇ (X5 ◇ X5)))))) := superpose eq3191 eq9 -- superposition 9,3191
    have eq3722 (X1 X2 X3 X4 X5 : G) : (X3 ◇ (X5 ◇ X5)) = ((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ ((X4 ◇ X3) ◇ X2)) ◇ (X3 ◇ X4))) ◇ ((X3 ◇ (X5 ◇ X5)) ◇ (X3 ◇ (X5 ◇ X5))))) := superpose eq528 eq3686 -- forward demodulation 3686,528
    have eq3814 (X3 X5 : G) : (X3 ◇ (X5 ◇ X5)) = X3 := superpose eq978 eq3722 -- forward demodulation 3722,978
    have eq4348 : sK0 ≠ sK0 := superpose eq3814 eq991 -- superposition 991,3814
    subsumption eq4348 rfl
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
  have eq7 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ ((X3 ◇ X0) ◇ X2)) ◇ (X0 ◇ X3)))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := mod_symm (h11 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq10 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 10
  have eq11 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 12
  have eq13 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 14
  have eq15 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 16
  have eq17 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 18
  have eq19 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 20
  have eq21 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 22
  have eq23 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq22 ..) -- reorient equations 22
  have eq24 : sK0 ≠ sKf9 := mod_symm eq9 -- definition folding 9,23,21,19,17,11,15,13,11
  have eq26 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq11 eq8 -- superposition 8,11
  have eq37 (X0 X1 : G) : sK1 = ((X0 ◇ X0) ◇ (X1 ◇ ((sK1 ◇ (sKf6 ◇ X1)) ◇ (sK1 ◇ sKf3)))) := superpose eq17 eq7 -- superposition 7,17
  have eq44 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ (X0 ◇ (X0 ◇ X2)))) = X0 := superpose eq8 eq7 -- superposition 7,8
  have eq49 (X0 X1 : G) : sK1 = ((X0 ◇ X0) ◇ (X1 ◇ ((sK1 ◇ (sKf3 ◇ X1)) ◇ sKf3))) := superpose eq11 eq7 -- superposition 7,11
  have eq56 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ (X1 ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1)))) = X0 := superpose eq8 eq7 -- superposition 7,8
  have eq59 (X0 X1 : G) : sK1 = ((X0 ◇ X0) ◇ (X1 ◇ (sK1 ◇ (sKf3 ◇ X1)))) := superpose eq26 eq49 -- forward demodulation 49,26
  have eq63 (X0 X1 : G) : sK1 = ((X0 ◇ X0) ◇ (X1 ◇ ((sK1 ◇ (sKf6 ◇ X1)) ◇ sK1))) := superpose eq26 eq37 -- forward demodulation 37,26
  have eq69 (X0 : G) : sK1 = (sKf3 ◇ (X0 ◇ (sK1 ◇ (sKf3 ◇ X0)))) := superpose eq11 eq59 -- superposition 59,11
  have eq74 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ (sKf3 ◇ sK1)) := superpose eq8 eq59 -- superposition 59,8
  have eq83 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ sKf6) := superpose eq17 eq74 -- forward demodulation 74,17
  have eq89 : sK1 = (sKf3 ◇ sKf6) := superpose eq11 eq83 -- superposition 83,11
  have eq109 (X0 X1 : G) : sKf3 = ((X0 ◇ X0) ◇ ((sK1 ◇ (sKf3 ◇ (X1 ◇ sKf3))) ◇ (sK1 ◇ (sKf3 ◇ X1)))) := superpose eq69 eq7 -- superposition 7,69
  have eq114 (X0 X1 : G) : sKf3 = ((X0 ◇ X0) ◇ ((sK1 ◇ (sKf3 ◇ X1)) ◇ (sK1 ◇ (sKf3 ◇ X1)))) := superpose eq26 eq109 -- forward demodulation 109,26
  have eq120 (X0 : G) : sKf3 = (X0 ◇ X0) := superpose eq8 eq114 -- forward demodulation 114,8
  have eq128 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ (sKf3 ◇ X1)) ◇ sKf3))) = X2 := superpose eq120 eq7 -- superposition 7,120
  have eq136 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ (sKf3 ◇ X1)))) = X2 := superpose eq26 eq128 -- forward demodulation 128,26
  have eq140 (X1 X2 : G) : (sKf3 ◇ (X1 ◇ (X2 ◇ (sKf3 ◇ X1)))) = X2 := superpose eq120 eq136 -- forward demodulation 136,120
  have eq287 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq8 eq140 -- superposition 140,8
  have eq321 (X0 X1 : G) : (sKf3 ◇ X0) = (X1 ◇ (X0 ◇ (sKf3 ◇ X1))) := superpose eq140 eq287 -- superposition 287,140
  have eq323 : sK0 = (sKf3 ◇ sKf4) := superpose eq13 eq287 -- superposition 287,13
  have eq349 (X0 : G) : (sKf3 ◇ (sKf4 ◇ (X0 ◇ sK0))) = X0 := superpose eq323 eq140 -- superposition 140,323
  have eq483 (X0 X1 X2 X3 : G) : ((X3 ◇ X0) ◇ (X0 ◇ (X0 ◇ X3))) = ((X1 ◇ X1) ◇ (X0 ◇ (((X3 ◇ X0) ◇ (X0 ◇ (X0 ◇ X3))) ◇ (((X3 ◇ X0) ◇ (X0 ◇ (X0 ◇ X3))) ◇ (X2 ◇ X2))))) := superpose eq44 eq44 -- superposition 44,44
  have eq640 (X0 X1 X3 : G) : ((X3 ◇ X0) ◇ (X0 ◇ (X0 ◇ X3))) = ((X1 ◇ X1) ◇ (X0 ◇ (((X3 ◇ X0) ◇ (X0 ◇ (X0 ◇ X3))) ◇ ((X3 ◇ X0) ◇ (X0 ◇ (X0 ◇ X3)))))) := superpose eq8 eq483 -- forward demodulation 483,8
  have eq704 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X0) = ((X3 ◇ X0) ◇ (X0 ◇ (X0 ◇ X3))) := superpose eq8 eq640 -- forward demodulation 640,8
  have eq753 (X0 X3 : G) : (sKf3 ◇ X0) = ((X3 ◇ X0) ◇ (X0 ◇ (X0 ◇ X3))) := superpose eq120 eq704 -- forward demodulation 704,120
  have eq782 (X0 : G) : (sKf3 ◇ X0) = (sKf4 ◇ (X0 ◇ sK0)) := superpose eq349 eq287 -- superposition 287,349
  have eq1371 (X0 X1 : G) : (sKf3 ◇ X1) = ((sKf3 ◇ X0) ◇ (X1 ◇ X0)) := superpose eq287 eq321 -- superposition 321,287
  have eq2244 (X0 X1 : G) : (sKf3 ◇ (sKf3 ◇ X1)) = ((sKf3 ◇ (X0 ◇ X1)) ◇ (sKf3 ◇ X0)) := superpose eq1371 eq1371 -- superposition 1371,1371
  have eq2298 (X0 : G) : (sKf3 ◇ sKf4) = ((sKf3 ◇ (X0 ◇ sK0)) ◇ (sKf3 ◇ X0)) := superpose eq782 eq1371 -- superposition 1371,782
  have eq2349 (X0 : G) : sK0 = ((sKf3 ◇ (X0 ◇ sK0)) ◇ (sKf3 ◇ X0)) := superpose eq323 eq2298 -- forward demodulation 2298,323
  have eq2400 (X0 X1 : G) : ((sKf3 ◇ (X0 ◇ X1)) ◇ (sKf3 ◇ X0)) = X1 := superpose eq287 eq2244 -- forward demodulation 2244,287
  have eq7023 (X0 X1 X2 : G) : (sKf3 ◇ (X1 ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1)))) = (X0 ◇ ((X1 ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X1 ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1))) ◇ (X2 ◇ X2)))) := superpose eq56 eq753 -- superposition 753,56
  have eq7368 (X0 X1 : G) : (sKf3 ◇ (X1 ◇ X0)) = ((sKf3 ◇ (X0 ◇ (X0 ◇ X1))) ◇ (sKf3 ◇ X0)) := superpose eq753 eq1371 -- superposition 1371,753
  have eq7371 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ X0)) := superpose eq2400 eq7368 -- forward demodulation 7368,2400
  have eq7674 (X0 X1 : G) : (sKf3 ◇ (X1 ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1)))) = (X0 ◇ ((X1 ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1))) ◇ (X1 ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1))))) := superpose eq8 eq7023 -- forward demodulation 7023,8
  have eq7827 (X0 X1 : G) : (sKf3 ◇ (X1 ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1)))) = X0 := superpose eq8 eq7674 -- forward demodulation 7674,8
  have eq7940 (X0 X1 : G) : ((X0 ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1) = X0 := superpose eq7371 eq7827 -- forward demodulation 7827,7371
  have eq8010 (X0 X1 : G) : ((X0 ◇ (sKf3 ◇ X1)) ◇ X1) = X0 := superpose eq120 eq7940 -- forward demodulation 7940,120
  have eq8023 (X0 X1 : G) : ((X1 ◇ X0) ◇ (sKf3 ◇ X0)) = X1 := superpose eq287 eq8010 -- superposition 8010,287
  have eq9961 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ (sK2 ◇ ((sK1 ◇ sKf7) ◇ sK1))) := superpose eq19 eq63 -- superposition 63,19
  have eq10045 : sK1 = (sKf3 ◇ (sK2 ◇ ((sK1 ◇ sKf7) ◇ sK1))) := superpose eq120 eq9961 -- forward demodulation 9961,120
  have eq10075 : sK1 = (((sK1 ◇ sKf7) ◇ sK1) ◇ sK2) := superpose eq7371 eq10045 -- forward demodulation 10045,7371
  have eq10116 (X0 X1 : G) : sK2 = ((X0 ◇ X0) ◇ (X1 ◇ ((sK2 ◇ (sK1 ◇ X1)) ◇ (sK2 ◇ ((sK1 ◇ sKf7) ◇ sK1))))) := superpose eq10075 eq7 -- superposition 7,10075
  have eq10128 : (sK1 ◇ (sKf3 ◇ sK2)) = ((sK1 ◇ sKf7) ◇ sK1) := superpose eq10075 eq8023 -- superposition 8023,10075
  have eq10140 (X0 X1 : G) : sK2 = ((X0 ◇ X0) ◇ (X1 ◇ ((sK2 ◇ (sK1 ◇ X1)) ◇ (sK2 ◇ (sK1 ◇ (sKf3 ◇ sK2)))))) := superpose eq10128 eq10116 -- forward demodulation 10116,10128
  have eq10149 (X0 X1 : G) : sK2 = ((X0 ◇ X0) ◇ (X1 ◇ ((sK2 ◇ (sK1 ◇ X1)) ◇ (sKf3 ◇ sK1)))) := superpose eq321 eq10140 -- forward demodulation 10140,321
  have eq10156 (X0 X1 : G) : sK2 = ((X0 ◇ X0) ◇ (X1 ◇ ((sK2 ◇ (sK1 ◇ X1)) ◇ sKf6))) := superpose eq17 eq10149 -- forward demodulation 10149,17
  have eq10161 (X1 : G) : sK2 = (sKf3 ◇ (X1 ◇ ((sK2 ◇ (sK1 ◇ X1)) ◇ sKf6))) := superpose eq120 eq10156 -- forward demodulation 10156,120
  have eq10164 (X1 : G) : sK2 = (((sK2 ◇ (sK1 ◇ X1)) ◇ sKf6) ◇ X1) := superpose eq7371 eq10161 -- forward demodulation 10161,7371
  have eq10720 (X0 X1 : G) : sKf6 = ((X0 ◇ X0) ◇ (X1 ◇ ((sKf6 ◇ sK2) ◇ (sKf6 ◇ (sK2 ◇ (sK1 ◇ X1)))))) := superpose eq10164 eq7 -- superposition 7,10164
  have eq10732 (X0 : G) : ((sKf3 ◇ X0) ◇ sK2) = (sKf3 ◇ ((sK2 ◇ (sK1 ◇ X0)) ◇ sKf6)) := superpose eq10164 eq1371 -- superposition 1371,10164
  have eq10782 (X0 : G) : ((sKf3 ◇ X0) ◇ sK2) = (sKf6 ◇ (sK2 ◇ (sK1 ◇ X0))) := superpose eq7371 eq10732 -- forward demodulation 10732,7371
  have eq10793 (X0 X1 : G) : sKf6 = ((X0 ◇ X0) ◇ (X1 ◇ (sKf7 ◇ (sKf6 ◇ (sK2 ◇ (sK1 ◇ X1)))))) := superpose eq19 eq10720 -- forward demodulation 10720,19
  have eq10823 (X0 X1 : G) : sKf6 = ((X0 ◇ X0) ◇ (X1 ◇ (sKf7 ◇ ((sKf3 ◇ X1) ◇ sK2)))) := superpose eq10782 eq10793 -- forward demodulation 10793,10782
  have eq10839 (X1 : G) : sKf6 = (sKf3 ◇ (X1 ◇ (sKf7 ◇ ((sKf3 ◇ X1) ◇ sK2)))) := superpose eq120 eq10823 -- forward demodulation 10823,120
  have eq10846 (X1 : G) : sKf6 = ((sKf7 ◇ ((sKf3 ◇ X1) ◇ sK2)) ◇ X1) := superpose eq7371 eq10839 -- forward demodulation 10839,7371
  have eq11294 : sK0 = ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ (sKf7 ◇ ((sKf3 ◇ sK0) ◇ sK2)))) := superpose eq10846 eq2349 -- superposition 2349,10846
  have eq11331 : sK0 = ((sKf3 ◇ sKf6) ◇ (((sKf3 ◇ sK0) ◇ sK2) ◇ sKf7)) := superpose eq7371 eq11294 -- forward demodulation 11294,7371
  have eq11423 : sK0 = ((sKf3 ◇ sKf6) ◇ ((sKf4 ◇ sK2) ◇ sKf7)) := superpose eq13 eq11331 -- forward demodulation 11331,13
  have eq11465 : sK0 = ((sKf3 ◇ sKf6) ◇ (sKf5 ◇ sKf7)) := superpose eq15 eq11423 -- forward demodulation 11423,15
  have eq11492 : sK0 = ((sKf3 ◇ sKf6) ◇ sKf8) := superpose eq21 eq11465 -- forward demodulation 11465,21
  have eq11503 : sK0 = (sK1 ◇ sKf8) := superpose eq89 eq11492 -- forward demodulation 11492,89
  have eq11557 : sK0 = sKf9 := superpose eq11503 eq23 -- superposition 23,11503
  subsumption eq11557 eq24

set_option maxHeartbeats 1500000 in
theorem Equation68653719_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation68653719 G) : Equation42323216 G := by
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
  have eq7 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ ((X3 ◇ X1) ◇ X2)) ◇ (X1 ◇ X3)))) = X0 := mod_symm (h ..)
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
  have eq25 (X0 X1 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ (sKf3 ◇ X0)) ◇ sKf3))) = X1 := superpose eq9 eq7 -- superposition 7,9
  have eq27 (X0 X1 : G) : ((sK0 ◇ sK0) ◇ (X0 ◇ ((X1 ◇ (sKf4 ◇ X0)) ◇ (sK0 ◇ sKf3)))) = X1 := superpose eq11 eq7 -- superposition 7,11
  have eq28 (X0 X1 : G) : ((sK1 ◇ sK1) ◇ (X0 ◇ ((X1 ◇ (sKf6 ◇ X0)) ◇ (sK1 ◇ sKf3)))) = X1 := superpose eq15 eq7 -- superposition 7,15
  have eq37 (X0 X1 : G) : ((sKf3 ◇ sKf3) ◇ (X0 ◇ ((X1 ◇ ((sK0 ◇ sKf3) ◇ X0)) ◇ sKf4))) = X1 := superpose eq11 eq7 -- superposition 7,11
  have eq38 (X0 X1 : G) : ((sKf3 ◇ sKf3) ◇ (X0 ◇ ((X1 ◇ ((sK1 ◇ sKf3) ◇ X0)) ◇ sKf6))) = X1 := superpose eq15 eq7 -- superposition 7,15
  have eq39 (X0 X1 : G) : ((sKf4 ◇ sKf4) ◇ (X0 ◇ ((X1 ◇ ((sK2 ◇ sKf4) ◇ X0)) ◇ sKf5))) = X1 := superpose eq13 eq7 -- superposition 7,13
  have eq43 (X0 X1 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ (sKf6 ◇ X0)) ◇ (sK1 ◇ sKf3)))) = X1 := superpose eq9 eq28 -- forward demodulation 28,9
  have eq44 (X0 : G) : (sKf3 ◇ (sK0 ◇ ((X0 ◇ sKf4) ◇ sKf3))) = X0 := superpose eq11 eq25 -- superposition 25,11
  have eq45 (X0 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ sKf6) ◇ sKf3))) = X0 := superpose eq15 eq25 -- superposition 25,15
  have eq46 (X0 X1 X2 : G) : (sKf3 ◇ ((X1 ◇ ((X0 ◇ (sKf3 ◇ X1)) ◇ sKf3)) ◇ ((X2 ◇ X0) ◇ sKf3))) = X2 := superpose eq25 eq25 -- superposition 25,25
  have eq48 (X0 : G) : sKf3 = (sKf3 ◇ (((X0 ◇ (sKf3 ◇ sKf3)) ◇ sKf3) ◇ (X0 ◇ sKf3))) := superpose eq25 eq25 -- superposition 25,25
  have eq52 (X0 X1 : G) : (sKf3 ◇ ((sK0 ◇ ((X0 ◇ sKf4) ◇ sKf3)) ◇ ((X1 ◇ X0) ◇ sKf3))) = X1 := superpose eq44 eq25 -- superposition 25,44
  have eq55 (X0 X1 : G) : (sKf3 ◇ ((sK1 ◇ ((X0 ◇ sKf6) ◇ sKf3)) ◇ ((X1 ◇ X0) ◇ sKf3))) = X1 := superpose eq45 eq25 -- superposition 25,45
  have eq66 (X0 : G) : (sKf3 ◇ (sK2 ◇ ((X0 ◇ sKf7) ◇ (sK1 ◇ sKf3)))) = X0 := superpose eq17 eq43 -- superposition 43,17
  have eq77 : sKf5 = (sKf3 ◇ (sK2 ◇ (sKf8 ◇ (sK1 ◇ sKf3)))) := superpose eq19 eq66 -- superposition 66,19
  have eq120 (X0 : G) : ((sK0 ◇ sK0) ◇ (sK2 ◇ ((X0 ◇ sKf5) ◇ (sK0 ◇ sKf3)))) = X0 := superpose eq13 eq27 -- superposition 27,13
  have eq638 : sKf3 = (((sKf3 ◇ sKf3) ◇ (sKf3 ◇ sKf3)) ◇ sKf3) := superpose eq46 eq7 -- superposition 7,46
  have eq646 : (sKf3 ◇ sKf3) = (sKf3 ◇ (sKf3 ◇ sKf3)) := superpose eq638 eq25 -- superposition 25,638
  have eq661 : sKf3 = (sKf3 ◇ (((sKf3 ◇ sKf3) ◇ sKf3) ◇ (sKf3 ◇ sKf3))) := superpose eq646 eq48 -- superposition 48,646
  have eq680 : sKf3 = ((sKf3 ◇ sKf3) ◇ ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ (sKf3 ◇ (sKf3 ◇ sKf3))))) := superpose eq661 eq7 -- superposition 7,661
  have eq686 : sKf3 = ((sKf3 ◇ sKf3) ◇ ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ (sKf3 ◇ sKf3)))) := superpose eq646 eq680 -- forward demodulation 680,646
  have eq687 : sKf3 = ((sKf3 ◇ sKf3) ◇ ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ sKf3))) := superpose eq646 eq686 -- forward demodulation 686,646
  have eq689 : (sKf3 ◇ sKf3) = ((sKf3 ◇ sKf3) ◇ ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ (sKf3 ◇ sKf3)))) := superpose eq687 eq7 -- superposition 7,687
  have eq695 : (sKf3 ◇ sKf3) = ((sKf3 ◇ sKf3) ◇ ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ sKf3))) := superpose eq646 eq689 -- forward demodulation 689,646
  have eq696 : sKf3 = (sKf3 ◇ sKf3) := superpose eq687 eq695 -- forward demodulation 695,687
  have eq697 (X0 X1 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ ((sK0 ◇ sKf3) ◇ X0)) ◇ sKf4))) = X1 := superpose eq696 eq37 -- superposition 37,696
  have eq698 (X0 X1 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ ((sK1 ◇ sKf3) ◇ X0)) ◇ sKf6))) = X1 := superpose eq696 eq38 -- superposition 38,696
  have eq699 (X0 : G) : sKf3 = (sKf3 ◇ (((X0 ◇ sKf3) ◇ sKf3) ◇ (X0 ◇ sKf3))) := superpose eq696 eq48 -- superposition 48,696
  have eq708 (X0 : G) : (sKf3 ◇ (sKf3 ◇ ((X0 ◇ sKf3) ◇ sKf3))) = X0 := superpose eq696 eq25 -- superposition 25,696
  have eq713 (X0 : G) : sKf3 = (sKf3 ◇ ((X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3)) ◇ (sKf3 ◇ sKf3))) := superpose eq696 eq46 -- superposition 46,696
  have eq720 (X0 : G) : sKf3 = (sKf3 ◇ ((X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3)) ◇ sKf3)) := superpose eq696 eq713 -- forward demodulation 713,696
  have eq751 (X0 : G) : sKf3 = ((sKf3 ◇ sKf3) ◇ ((X0 ◇ sKf3) ◇ (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf3))))) := superpose eq699 eq7 -- superposition 7,699
  have eq761 (X0 : G) : sKf3 = (sKf3 ◇ ((X0 ◇ sKf3) ◇ (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf3))))) := superpose eq696 eq751 -- forward demodulation 751,696
  have eq1070 (X0 : G) : sKf3 = (sKf3 ◇ (((X0 ◇ sKf3) ◇ sKf3) ◇ X0)) := superpose eq708 eq761 -- superposition 761,708
  have eq1120 (X0 : G) : sKf3 = ((sKf3 ◇ sKf3) ◇ (X0 ◇ (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf3))))) := superpose eq1070 eq7 -- superposition 7,1070
  have eq1130 (X0 : G) : sKf3 = (sKf3 ◇ (X0 ◇ (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf3))))) := superpose eq696 eq1120 -- forward demodulation 1120,696
  have eq1148 (X0 : G) : sKf3 = (sKf3 ◇ ((X0 ◇ sKf3) ◇ X0)) := superpose eq708 eq1130 -- superposition 1130,708
  have eq1156 : sKf3 = (sKf3 ◇ ((sKf3 ◇ (sKf3 ◇ ((sK0 ◇ sKf3) ◇ sKf3))) ◇ (sKf3 ◇ sKf4))) := superpose eq1130 eq697 -- superposition 697,1130
  have eq1186 : sKf3 = (sKf3 ◇ (sK0 ◇ (sKf3 ◇ sKf4))) := superpose eq708 eq1156 -- forward demodulation 1156,708
  have eq1223 (X0 : G) : sKf3 = (sKf3 ◇ ((((X0 ◇ sKf3) ◇ X0) ◇ ((sKf3 ◇ sKf3) ◇ sKf3)) ◇ sKf3)) := superpose eq1148 eq720 -- superposition 720,1148
  have eq1226 (X0 : G) : sKf3 = ((sKf3 ◇ sKf3) ◇ (X0 ◇ (sKf3 ◇ (sKf3 ◇ X0)))) := superpose eq1148 eq7 -- superposition 7,1148
  have eq1242 (X0 : G) : sKf3 = (sKf3 ◇ (X0 ◇ (sKf3 ◇ (sKf3 ◇ X0)))) := superpose eq696 eq1226 -- forward demodulation 1226,696
  have eq1243 (X0 : G) : sKf3 = (sKf3 ◇ ((((X0 ◇ sKf3) ◇ X0) ◇ (sKf3 ◇ sKf3)) ◇ sKf3)) := superpose eq696 eq1223 -- forward demodulation 1223,696
  have eq1247 (X0 : G) : sKf3 = (sKf3 ◇ ((((X0 ◇ sKf3) ◇ X0) ◇ sKf3) ◇ sKf3)) := superpose eq696 eq1243 -- forward demodulation 1243,696
  have eq1306 : sKf3 = (sKf3 ◇ ((sK0 ◇ (sKf3 ◇ sKf4)) ◇ (sKf3 ◇ sKf3))) := superpose eq1186 eq1242 -- superposition 1242,1186
  have eq1405 : sKf3 = (sKf3 ◇ ((sK0 ◇ (sKf3 ◇ sKf4)) ◇ sKf3)) := superpose eq696 eq1306 -- forward demodulation 1306,696
  have eq1538 (X0 : G) : (sKf3 ◇ sKf3) = ((X0 ◇ sKf3) ◇ X0) := superpose eq1247 eq708 -- superposition 708,1247
  have eq1560 (X0 : G) : sKf3 = ((X0 ◇ sKf3) ◇ X0) := superpose eq696 eq1538 -- forward demodulation 1538,696
  have eq1572 (X0 X1 : G) : ((sKf3 ◇ sKf3) ◇ (X0 ◇ ((X1 ◇ sKf3) ◇ (sKf3 ◇ X0)))) = X1 := superpose eq1560 eq7 -- superposition 7,1560
  have eq1581 (X0 : G) : (sKf3 ◇ (sK0 ◇ ((X0 ◇ sKf3) ◇ sKf4))) = X0 := superpose eq1560 eq697 -- superposition 697,1560
  have eq1583 (X0 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ sKf3) ◇ sKf6))) = X0 := superpose eq1560 eq698 -- superposition 698,1560
  have eq1605 (X0 : G) : (sKf3 ◇ (X0 ◇ (sKf3 ◇ sKf3))) = ((sKf3 ◇ X0) ◇ sKf3) := superpose eq1560 eq25 -- superposition 25,1560
  have eq1629 : (sKf4 ◇ sKf3) = (sKf3 ◇ (sK0 ◇ (sKf3 ◇ sKf3))) := superpose eq1560 eq44 -- superposition 44,1560
  have eq1633 : (sKf6 ◇ sKf3) = (sKf3 ◇ (sK1 ◇ (sKf3 ◇ sKf3))) := superpose eq1560 eq45 -- superposition 45,1560
  have eq1637 : (sKf6 ◇ sKf3) = (sKf3 ◇ (sK1 ◇ sKf3)) := superpose eq696 eq1633 -- forward demodulation 1633,696
  have eq1640 : (sKf4 ◇ sKf3) = (sKf3 ◇ (sK0 ◇ sKf3)) := superpose eq696 eq1629 -- forward demodulation 1629,696
  have eq1654 (X0 : G) : (sKf3 ◇ (X0 ◇ sKf3)) = ((sKf3 ◇ X0) ◇ sKf3) := superpose eq696 eq1605 -- forward demodulation 1605,696
  have eq1668 (X0 X1 : G) : (sKf3 ◇ (X0 ◇ ((X1 ◇ sKf3) ◇ (sKf3 ◇ X0)))) = X1 := superpose eq696 eq1572 -- forward demodulation 1572,696
  have eq1710 : sKf4 = (sKf3 ◇ (sK0 ◇ sKf3)) := superpose eq1560 eq1581 -- superposition 1581,1560
  have eq1724 : sKf4 = (sKf4 ◇ sKf3) := superpose eq1640 eq1710 -- superposition 1710,1640
  have eq1752 : sKf3 = (sKf4 ◇ sKf4) := superpose eq1724 eq1560 -- superposition 1560,1724
  have eq1772 : sKf4 = (sKf3 ◇ ((sK0 ◇ (sKf3 ◇ sKf3)) ◇ (sKf3 ◇ sKf3))) := superpose eq1752 eq52 -- superposition 52,1752
  have eq1775 : sKf4 = (sKf3 ◇ ((sK0 ◇ sKf3) ◇ sKf3)) := superpose eq696 eq1772 -- forward demodulation 1772,696
  have eq1809 : sK0 = (sKf3 ◇ sKf4) := superpose eq1775 eq708 -- superposition 708,1775
  have eq1836 : sKf3 = (sKf3 ◇ ((sK0 ◇ sK0) ◇ sKf3)) := superpose eq1809 eq1405 -- superposition 1405,1809
  have eq1837 : sKf3 = (sKf3 ◇ (sK0 ◇ sK0)) := superpose eq1809 eq1186 -- superposition 1186,1809
  have eq1883 : sKf3 = ((sK0 ◇ sK0) ◇ (sKf3 ◇ (sKf3 ◇ (sK0 ◇ sK0)))) := superpose eq1836 eq7 -- superposition 7,1836
  have eq1893 : sKf3 = ((sK0 ◇ sK0) ◇ (sKf3 ◇ sKf3)) := superpose eq1837 eq1883 -- forward demodulation 1883,1837
  have eq1898 : sKf3 = ((sK0 ◇ sK0) ◇ sKf3) := superpose eq696 eq1893 -- forward demodulation 1893,696
  have eq1916 : (sK0 ◇ sK0) = (sKf3 ◇ (sK0 ◇ (sKf3 ◇ sKf4))) := superpose eq1898 eq1581 -- superposition 1581,1898
  have eq1927 : sKf3 = (sK0 ◇ sK0) := superpose eq1186 eq1916 -- forward demodulation 1916,1186
  have eq1980 : sKf6 = (sKf3 ◇ (sK1 ◇ sKf3)) := superpose eq1560 eq1583 -- superposition 1583,1560
  have eq1995 : sKf6 = (sKf6 ◇ sKf3) := superpose eq1637 eq1980 -- superposition 1980,1637
  have eq2026 : sKf3 = (sKf6 ◇ sKf6) := superpose eq1995 eq1560 -- superposition 1560,1995
  have eq2047 : sKf6 = (sKf3 ◇ ((sK1 ◇ (sKf3 ◇ sKf3)) ◇ (sKf3 ◇ sKf3))) := superpose eq2026 eq55 -- superposition 55,2026
  have eq2052 : sKf6 = (sKf3 ◇ ((sK1 ◇ sKf3) ◇ sKf3)) := superpose eq696 eq2047 -- forward demodulation 2047,696
  have eq2117 : sK1 = (sKf3 ◇ sKf6) := superpose eq2052 eq708 -- superposition 708,2052
  have eq2266 : (sK1 ◇ sKf3) = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq2117 eq1654 -- superposition 1654,2117
  have eq2307 (X0 : G) : sKf3 = ((sKf3 ◇ (X0 ◇ sKf3)) ◇ (sKf3 ◇ X0)) := superpose eq1654 eq1560 -- superposition 1560,1654
  have eq2345 : (sK1 ◇ sKf3) = (sKf3 ◇ sKf6) := superpose eq1995 eq2266 -- forward demodulation 2266,1995
  have eq2410 : sK1 = (sK1 ◇ sKf3) := superpose eq2117 eq2345 -- forward demodulation 2345,2117
  have eq3927 (X0 : G) : (sKf3 ◇ X0) = (sKf3 ◇ (X0 ◇ sKf3)) := superpose eq1560 eq1668 -- superposition 1668,1560
  have eq4125 (X0 : G) : (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf3))) = X0 := superpose eq3927 eq708 -- superposition 708,3927
  have eq4210 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq3927 eq4125 -- forward demodulation 4125,3927
  have eq4327 : (sK2 ◇ (sKf8 ◇ (sK1 ◇ sKf3))) = (sKf3 ◇ sKf5) := superpose eq77 eq4210 -- superposition 4210,77
  have eq4338 (X0 : G) : (X0 ◇ sKf3) = (sKf3 ◇ (sKf3 ◇ X0)) := superpose eq3927 eq4210 -- superposition 4210,3927
  have eq4404 (X0 : G) : ((X0 ◇ ((sK1 ◇ sKf3) ◇ sKf3)) ◇ sKf6) = X0 := superpose eq4210 eq698 -- superposition 698,4210
  have eq4420 (X0 : G) : sKf3 = ((sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) ◇ X0) := superpose eq4210 eq2307 -- superposition 2307,4210
  have eq4439 (X0 : G) : sKf3 = ((sKf3 ◇ (sKf3 ◇ X0)) ◇ X0) := superpose eq3927 eq4420 -- forward demodulation 4420,3927
  have eq4446 (X0 : G) : ((X0 ◇ (sK1 ◇ sKf3)) ◇ sKf6) = X0 := superpose eq2410 eq4404 -- forward demodulation 4404,2410
  have eq4492 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq4210 eq4338 -- forward demodulation 4338,4210
  have eq4500 : (sKf3 ◇ sKf5) = (sK2 ◇ (sKf8 ◇ sK1)) := superpose eq2410 eq4327 -- forward demodulation 4327,2410
  have eq4543 (X0 : G) : sKf3 = (X0 ◇ X0) := superpose eq4210 eq4439 -- forward demodulation 4439,4210
  have eq4546 (X0 : G) : ((X0 ◇ sK1) ◇ sKf6) = X0 := superpose eq2410 eq4446 -- forward demodulation 4446,2410
  have eq4606 (X0 : G) : (sKf3 ◇ (sK0 ◇ (X0 ◇ sKf4))) = X0 := superpose eq4492 eq1581 -- superposition 1581,4492
  have eq4686 (X0 : G) : ((sKf4 ◇ sKf4) ◇ (sKf3 ◇ ((X0 ◇ (sK2 ◇ sKf4)) ◇ sKf5))) = X0 := superpose eq4492 eq39 -- superposition 39,4492
  have eq4803 (X0 : G) : (sKf3 ◇ (sKf3 ◇ ((X0 ◇ (sK2 ◇ sKf4)) ◇ sKf5))) = X0 := superpose eq1752 eq4686 -- forward demodulation 4686,1752
  have eq4855 (X0 : G) : ((X0 ◇ (sK2 ◇ sKf4)) ◇ sKf5) = X0 := superpose eq4210 eq4803 -- forward demodulation 4803,4210
  have eq4942 : sKf5 = ((sK0 ◇ sK0) ◇ (sK2 ◇ (sKf3 ◇ (sK0 ◇ sKf3)))) := superpose eq4543 eq120 -- superposition 120,4543
  have eq5030 : sKf5 = ((sK0 ◇ sK0) ◇ (sK2 ◇ (sKf3 ◇ sK0))) := superpose eq3927 eq4942 -- forward demodulation 4942,3927
  have eq5083 : sKf5 = ((sK0 ◇ sK0) ◇ (sK2 ◇ sKf4)) := superpose eq11 eq5030 -- forward demodulation 5030,11
  have eq5111 : sKf5 = (sKf3 ◇ (sK2 ◇ sKf4)) := superpose eq1927 eq5083 -- forward demodulation 5083,1927
  have eq5377 : (sK2 ◇ sKf4) = (sKf3 ◇ sKf5) := superpose eq5111 eq4210 -- superposition 4210,5111
  have eq5645 : (sK2 ◇ sKf4) = (sK2 ◇ (sKf8 ◇ sK1)) := superpose eq5377 eq4500 -- forward demodulation 4500,5377
  have eq5650 : sK2 = (sKf3 ◇ ((sK1 ◇ (((sKf8 ◇ sK1) ◇ sKf6) ◇ sKf3)) ◇ ((sK2 ◇ sKf4) ◇ sKf3))) := superpose eq5645 eq55 -- superposition 55,5645
  have eq5657 : sK2 = (sKf3 ◇ ((sK1 ◇ (((sKf8 ◇ sK1) ◇ sKf6) ◇ sKf3)) ◇ (sK2 ◇ sKf4))) := superpose eq4492 eq5650 -- forward demodulation 5650,4492
  have eq5661 : sK2 = (sKf3 ◇ ((sK1 ◇ ((sKf8 ◇ sK1) ◇ sKf6)) ◇ (sK2 ◇ sKf4))) := superpose eq4492 eq5657 -- forward demodulation 5657,4492
  have eq5663 : sK2 = (sKf3 ◇ ((sK1 ◇ sKf8) ◇ (sK2 ◇ sKf4))) := superpose eq4546 eq5661 -- forward demodulation 5661,4546
  have eq5664 : sK2 = (sKf3 ◇ (sKf9 ◇ (sK2 ◇ sKf4))) := superpose eq21 eq5663 -- forward demodulation 5663,21
  have eq5685 (X0 : G) : (sKf3 ◇ X0) = (sK0 ◇ (X0 ◇ sKf4)) := superpose eq4606 eq4210 -- superposition 4210,4606
  have eq7141 : (sKf9 ◇ (sK2 ◇ sKf4)) = (sKf3 ◇ sK2) := superpose eq5664 eq4210 -- superposition 4210,5664
  have eq7213 : sK0 = ((sKf3 ◇ sK2) ◇ sKf5) := superpose eq5685 eq4855 -- superposition 4855,5685
  have eq8265 : sKf9 = ((sKf3 ◇ sK2) ◇ sKf5) := superpose eq7141 eq4855 -- superposition 4855,7141
  have eq8276 : sK0 = sKf9 := superpose eq7213 eq8265 -- forward demodulation 8265,7213
  subsumption eq8276 eq22

set_option maxHeartbeats 1500000 in
theorem Equation69577454_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation69577454 G) : Equation42323216 G := by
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
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ X3))) = X0 := mod_symm (h ..)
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
  have eq23 (X0 X1 X2 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ sK1)) ◇ X2))) = X0 := superpose eq9 eq6 -- superposition 6,9
  have eq24 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ ((sKf3 ◇ X2) ◇ X0)) ◇ X2))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq25 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X2 ◇ (X0 ◇ X1)) ◇ (X3 ◇ ((X0 ◇ (((X4 ◇ X4) ◇ X5) ◇ X3)) ◇ X5))))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq26 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X1))) ◇ X3)) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X1))) ◇ X3))) ◇ (((X1 ◇ X1) ◇ ((X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X1))) ◇ X3)) ◇ ((X4 ◇ X0) ◇ (X1 ◇ X1)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq37 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ (sKf4 ◇ X0)) ◇ sK0))) = X1 := superpose eq11 eq24 -- superposition 24,11
  have eq38 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ ((X1 ◇ (sKf6 ◇ X0)) ◇ sK1))) = X1 := superpose eq15 eq24 -- superposition 24,15
  have eq52 (X0 : G) : ((sK2 ◇ sK2) ◇ (sK2 ◇ ((X0 ◇ sKf5) ◇ sK0))) = X0 := superpose eq13 eq37 -- superposition 37,13
  have eq56 (X0 X1 X2 : G) : (sKf3 ◇ (sK1 ◇ ((X1 ◇ (X0 ◇ sK1)) ◇ (X2 ◇ ((X0 ◇ (sKf4 ◇ X2)) ◇ sK0))))) = X1 := superpose eq37 eq23 -- superposition 23,37
  have eq62 (X0 X1 : G) : (sKf3 ◇ (sK1 ◇ ((X1 ◇ (X0 ◇ sK1)) ◇ (sK2 ◇ ((X0 ◇ sKf5) ◇ sK0))))) = X1 := superpose eq52 eq23 -- superposition 23,52
  have eq65 (X0 : G) : ((sK2 ◇ sK2) ◇ (sK2 ◇ ((X0 ◇ sKf7) ◇ sK1))) = X0 := superpose eq17 eq38 -- superposition 38,17
  have eq77 : sKf5 = ((sK2 ◇ sK2) ◇ (sK2 ◇ (sKf8 ◇ sK1))) := superpose eq19 eq65 -- superposition 65,19
  have eq85 (X0 : G) : (sKf3 ◇ (sK1 ◇ ((X0 ◇ sKf6) ◇ (sK2 ◇ ((sKf3 ◇ sKf5) ◇ sK0))))) = X0 := superpose eq15 eq62 -- superposition 62,15
  have eq132 (X0 : G) : (X0 ◇ sK1) = (sKf3 ◇ (sK1 ◇ X0)) := superpose eq37 eq56 -- superposition 56,37
  have eq142 : sKf3 = (sKf3 ◇ sKf3) := superpose eq9 eq132 -- superposition 132,9
  have eq143 : (sKf8 ◇ sK1) = (sKf3 ◇ sKf9) := superpose eq21 eq132 -- superposition 132,21
  have eq301 (X0 X1 : G) : (X0 ◇ X1) = ((X1 ◇ X1) ◇ (X1 ◇ X0)) := superpose eq6 eq25 -- superposition 25,6
  have eq428 (X0 : G) : (X0 ◇ sKf3) = (sKf3 ◇ (sKf3 ◇ X0)) := superpose eq142 eq301 -- superposition 301,142
  have eq458 : (sK0 ◇ sKf3) = ((sKf3 ◇ sKf3) ◇ sKf4) := superpose eq11 eq301 -- superposition 301,11
  have eq459 : (sK1 ◇ sKf3) = ((sKf3 ◇ sKf3) ◇ sKf6) := superpose eq15 eq301 -- superposition 301,15
  have eq461 : (sK2 ◇ sKf4) = ((sKf4 ◇ sKf4) ◇ sKf5) := superpose eq13 eq301 -- superposition 301,13
  have eq479 (X0 X1 : G) : (((X0 ◇ (sKf4 ◇ X1)) ◇ sK0) ◇ X1) = X0 := superpose eq301 eq37 -- superposition 37,301
  have eq487 : sKf5 = ((sKf8 ◇ sK1) ◇ sK2) := superpose eq301 eq77 -- superposition 77,301
  have eq497 (X0 : G) : (X0 ◇ X0) = (sKf3 ◇ (sK1 ◇ ((sK1 ◇ X0) ◇ (sK2 ◇ ((X0 ◇ sKf5) ◇ sK0))))) := superpose eq301 eq62 -- superposition 62,301
  have eq506 (X0 : G) : (sKf4 ◇ sKf4) = ((X0 ◇ X0) ◇ (X0 ◇ ((X0 ◇ sKf4) ◇ sK0))) := superpose eq301 eq37 -- superposition 37,301
  have eq527 (X0 : G) : (sKf4 ◇ sKf4) = (((X0 ◇ sKf4) ◇ sK0) ◇ X0) := superpose eq301 eq506 -- forward demodulation 506,301
  have eq536 (X0 : G) : (X0 ◇ X0) = (((sK1 ◇ X0) ◇ (sK2 ◇ ((X0 ◇ sKf5) ◇ sK0))) ◇ sK1) := superpose eq132 eq497 -- forward demodulation 497,132
  have eq546 : sKf5 = ((sKf3 ◇ sKf9) ◇ sK2) := superpose eq143 eq487 -- forward demodulation 487,143
  have eq556 : (sK1 ◇ sKf3) = (sKf3 ◇ sKf6) := superpose eq142 eq459 -- forward demodulation 459,142
  have eq557 : (sK0 ◇ sKf3) = (sKf3 ◇ sKf4) := superpose eq142 eq458 -- forward demodulation 458,142
  have eq647 (X0 : G) : ((sK2 ◇ sK2) ◇ (sK2 ◇ ((X0 ◇ sKf5) ◇ sKf9))) = X0 := superpose eq546 eq24 -- superposition 24,546
  have eq651 (X0 : G) : (((X0 ◇ sKf5) ◇ sKf9) ◇ sK2) = X0 := superpose eq301 eq647 -- forward demodulation 647,301
  have eq744 (X0 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (sKf3 ◇ (X0 ◇ sKf3)) := superpose eq428 eq428 -- superposition 428,428
  have eq748 : (sKf6 ◇ sKf3) = (sKf3 ◇ (sK1 ◇ sKf3)) := superpose eq556 eq428 -- superposition 428,556
  have eq765 : (sKf3 ◇ sK1) = (sKf6 ◇ sKf3) := superpose eq132 eq748 -- forward demodulation 748,132
  have eq783 : sKf6 = (sKf6 ◇ sKf3) := superpose eq15 eq765 -- forward demodulation 765,15
  have eq784 (X0 : G) : ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ ((X0 ◇ sKf6) ◇ sK1))) = X0 := superpose eq783 eq38 -- superposition 38,783
  have eq788 : (sKf3 ◇ sKf6) = ((sKf6 ◇ sKf6) ◇ sKf6) := superpose eq783 eq301 -- superposition 301,783
  have eq791 : (sK1 ◇ sKf3) = ((sKf6 ◇ sKf6) ◇ sKf6) := superpose eq556 eq788 -- forward demodulation 788,556
  have eq795 (X0 : G) : (((X0 ◇ sKf6) ◇ sK1) ◇ sKf3) = X0 := superpose eq301 eq784 -- forward demodulation 784,301
  have eq822 : (sKf6 ◇ sKf6) = (sKf3 ◇ (sK1 ◇ ((sK1 ◇ sKf3) ◇ (sK2 ◇ ((sKf3 ◇ sKf5) ◇ sK0))))) := superpose eq791 eq85 -- superposition 85,791
  have eq827 : (sKf6 ◇ sKf6) = (((sK1 ◇ sKf3) ◇ (sK2 ◇ ((sKf3 ◇ sKf5) ◇ sK0))) ◇ sK1) := superpose eq132 eq822 -- forward demodulation 822,132
  have eq833 : (sKf3 ◇ sKf3) = (sKf6 ◇ sKf6) := superpose eq536 eq827 -- forward demodulation 827,536
  have eq836 : sKf3 = (sKf6 ◇ sKf6) := superpose eq142 eq833 -- forward demodulation 833,142
  have eq852 (X0 : G) : (sKf3 ◇ (sKf6 ◇ ((X0 ◇ sKf3) ◇ sK1))) = X0 := superpose eq836 eq38 -- superposition 38,836
  have eq854 (X0 : G) : (X0 ◇ sKf6) = (sKf3 ◇ (sKf6 ◇ X0)) := superpose eq836 eq301 -- superposition 301,836
  have eq858 (X0 : G) : (((X0 ◇ sKf3) ◇ sK1) ◇ sKf6) = X0 := superpose eq854 eq852 -- forward demodulation 852,854
  have eq907 (X0 : G) : sKf3 = ((X0 ◇ X0) ◇ (X0 ◇ ((X0 ◇ sKf6) ◇ sK1))) := superpose eq854 eq38 -- superposition 38,854
  have eq920 (X0 : G) : sKf3 = (((X0 ◇ sKf6) ◇ sK1) ◇ X0) := superpose eq301 eq907 -- forward demodulation 907,301
  have eq928 (X0 : G) : ((X0 ◇ sKf6) ◇ sK1) = ((X0 ◇ sK1) ◇ sKf6) := superpose eq795 eq858 -- superposition 858,795
  have eq929 : sK0 = (((sKf3 ◇ sKf4) ◇ sK1) ◇ sKf6) := superpose eq557 eq858 -- superposition 858,557
  have eq1086 (X0 : G) : (((sKf4 ◇ X0) ◇ sKf6) ◇ sK1) = ((X0 ◇ X0) ◇ (X0 ◇ (sKf3 ◇ sK0))) := superpose eq920 eq37 -- superposition 37,920
  have eq1132 (X0 : G) : ((sKf3 ◇ sK0) ◇ X0) = (((sKf4 ◇ X0) ◇ sKf6) ◇ sK1) := superpose eq301 eq1086 -- forward demodulation 1086,301
  have eq1176 (X0 : G) : ((sKf3 ◇ sK0) ◇ X0) = (((sKf4 ◇ X0) ◇ sK1) ◇ sKf6) := superpose eq928 eq1132 -- forward demodulation 1132,928
  have eq1215 (X0 : G) : (sKf4 ◇ X0) = (((sKf4 ◇ X0) ◇ sK1) ◇ sKf6) := superpose eq11 eq1176 -- forward demodulation 1176,11
  have eq1346 (X0 X1 X2 : G) : (sKf3 ◇ sKf9) = ((((X0 ◇ X0) ◇ ((sK2 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((X0 ◇ X0) ◇ ((sK2 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2))) ◇ (((X0 ◇ X0) ◇ ((sK2 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2)) ◇ (sKf5 ◇ (X0 ◇ X0)))) := superpose eq546 eq26 -- superposition 26,546
  have eq1349 (X0 X1 X2 X3 : G) : ((X0 ◇ sKf5) ◇ sKf9) = ((((X1 ◇ X1) ◇ ((sK2 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X1))) ◇ X3)) ◇ ((X1 ◇ X1) ◇ ((sK2 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X1))) ◇ X3))) ◇ (((X1 ◇ X1) ◇ ((sK2 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X1))) ◇ X3)) ◇ (X0 ◇ (X1 ◇ X1)))) := superpose eq651 eq26 -- superposition 26,651
  have eq1400 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ X2))) ◇ X4))) = X0 := superpose eq26 eq301 -- superposition 301,26
  have eq1462 (X0 X1 X2 X3 : G) : ((X0 ◇ sKf5) ◇ sKf9) = ((X0 ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((sK2 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X1 ◇ X1))) ◇ X3))) := superpose eq301 eq1349 -- forward demodulation 1349,301
  have eq1465 (X0 X1 X2 : G) : (sKf3 ◇ sKf9) = ((sKf5 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((sK2 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2))) := superpose eq301 eq1346 -- forward demodulation 1346,301
  have eq1516 : (sKf3 ◇ sKf9) = ((sKf5 ◇ sKf5) ◇ sKf9) := superpose eq1462 eq1465 -- forward demodulation 1465,1462
  have eq1540 (X0 X1 X2 : G) : (sKf5 ◇ sKf5) = ((((X0 ◇ X0) ◇ ((sKf9 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((X0 ◇ X0) ◇ ((sKf9 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2))) ◇ (((X0 ◇ X0) ◇ ((sKf9 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((sKf3 ◇ sKf9) ◇ (X0 ◇ X0)))) := superpose eq1516 eq26 -- superposition 26,1516
  have eq1545 (X0 X1 X2 : G) : (sKf5 ◇ sKf5) = (((sKf3 ◇ sKf9) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((sKf9 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2))) := superpose eq301 eq1540 -- forward demodulation 1540,301
  have eq1546 : sKf3 = (sKf5 ◇ sKf5) := superpose eq1400 eq1545 -- forward demodulation 1545,1400
  have eq1564 (X0 : G) : (X0 ◇ sKf5) = (sKf3 ◇ (sKf5 ◇ X0)) := superpose eq1546 eq301 -- superposition 301,1546
  have eq1832 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ (sKf4 ◇ X2)) ◇ sK0) = ((((X1 ◇ X1) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X1 ◇ X1))) ◇ X4)) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X1 ◇ X1))) ◇ X4))) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X1 ◇ X1))) ◇ X4)) ◇ (X0 ◇ (X1 ◇ X1)))) := superpose eq479 eq26 -- superposition 26,479
  have eq1906 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ (sKf4 ◇ X2)) ◇ sK0) = ((X0 ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ (X1 ◇ X1))) ◇ X4))) := superpose eq301 eq1832 -- forward demodulation 1832,301
  have eq2368 : ((sKf3 ◇ sKf4) ◇ sK0) = (((sKf4 ◇ sKf4) ◇ sK1) ◇ sKf6) := superpose eq527 eq858 -- superposition 858,527
  have eq2399 : (sKf4 ◇ sKf4) = ((sKf3 ◇ sKf4) ◇ sK0) := superpose eq1215 eq2368 -- forward demodulation 2368,1215
  have eq2461 : (sKf4 ◇ sKf4) = ((sKf4 ◇ sKf4) ◇ sKf3) := superpose eq2399 eq527 -- superposition 527,2399
  have eq2482 : (sKf3 ◇ (sKf4 ◇ sKf4)) = (((sKf4 ◇ sKf4) ◇ (sKf4 ◇ sKf4)) ◇ (sKf4 ◇ sKf4)) := superpose eq2461 eq301 -- superposition 301,2461
  have eq2485 : ((sKf4 ◇ sKf4) ◇ (sKf4 ◇ sKf4)) = (sKf3 ◇ (sKf4 ◇ sKf4)) := superpose eq301 eq2482 -- forward demodulation 2482,301
  have eq2495 : (sKf4 ◇ sKf4) = (sKf3 ◇ (sKf4 ◇ sKf4)) := superpose eq301 eq2485 -- forward demodulation 2485,301
  have eq2517 : sKf3 = (((sKf4 ◇ sKf4) ◇ sK0) ◇ sKf4) := superpose eq2495 eq479 -- superposition 479,2495
  have eq2530 : sKf3 = (sKf4 ◇ sKf4) := superpose eq527 eq2517 -- forward demodulation 2517,527
  have eq2550 : (sKf3 ◇ sKf5) = (sK2 ◇ sKf4) := superpose eq2530 eq461 -- superposition 461,2530
  have eq2551 (X0 : G) : (((X0 ◇ sKf3) ◇ sK0) ◇ sKf4) = X0 := superpose eq2530 eq479 -- superposition 479,2530
  have eq2584 (X0 X1 X2 : G) : sK2 = ((((X0 ◇ X0) ◇ ((sKf4 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((X0 ◇ X0) ◇ ((sKf4 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2))) ◇ (((X0 ◇ X0) ◇ ((sKf4 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2)) ◇ ((sKf3 ◇ sKf5) ◇ (X0 ◇ X0)))) := superpose eq2550 eq26 -- superposition 26,2550
  have eq2589 (X0 X1 X2 : G) : sK2 = (((sKf3 ◇ sKf5) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((sKf4 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) ◇ X2))) := superpose eq301 eq2584 -- forward demodulation 2584,301
  have eq2592 : sK2 = (((sKf3 ◇ sKf5) ◇ (sKf4 ◇ sKf4)) ◇ sK0) := superpose eq1906 eq2589 -- forward demodulation 2589,1906
  have eq2594 : sK2 = (((sKf3 ◇ sKf5) ◇ sKf3) ◇ sK0) := superpose eq2530 eq2592 -- forward demodulation 2592,2530
  have eq2595 : sK2 = ((sKf3 ◇ (sKf5 ◇ sKf3)) ◇ sK0) := superpose eq744 eq2594 -- forward demodulation 2594,744
  have eq2596 : sK2 = ((sKf3 ◇ sKf5) ◇ sK0) := superpose eq1564 eq2595 -- forward demodulation 2595,1564
  have eq2621 (X0 : G) : ((sK0 ◇ sK0) ◇ (sK0 ◇ ((X0 ◇ sK2) ◇ sKf5))) = X0 := superpose eq2596 eq24 -- superposition 24,2596
  have eq2627 (X0 : G) : (((X0 ◇ sK2) ◇ sKf5) ◇ sK0) = X0 := superpose eq301 eq2621 -- forward demodulation 2621,301
  have eq2717 : sK0 = (((sKf3 ◇ sKf4) ◇ sK0) ◇ sKf4) := superpose eq557 eq2551 -- superposition 2551,557
  have eq2734 : sK0 = ((sKf4 ◇ sKf4) ◇ sKf4) := superpose eq2399 eq2717 -- forward demodulation 2717,2399
  have eq2744 : sK0 = (sKf3 ◇ sKf4) := superpose eq2530 eq2734 -- forward demodulation 2734,2530
  have eq2755 : sK0 = ((sK0 ◇ sK1) ◇ sKf6) := superpose eq2744 eq929 -- superposition 929,2744
  have eq4074 : (sKf3 ◇ sKf9) = ((sKf5 ◇ sKf5) ◇ sK0) := superpose eq546 eq2627 -- superposition 2627,546
  have eq4110 : (sKf3 ◇ sK0) = (sKf3 ◇ sKf9) := superpose eq1546 eq4074 -- forward demodulation 4074,1546
  have eq4117 : sKf4 = (sKf3 ◇ sKf9) := superpose eq11 eq4110 -- forward demodulation 4110,11
  have eq4125 : (sKf3 ◇ sKf4) = (sKf9 ◇ sKf3) := superpose eq4117 eq428 -- superposition 428,4117
  have eq4138 : sK0 = (sKf9 ◇ sKf3) := superpose eq2744 eq4125 -- forward demodulation 4125,2744
  have eq4193 : sKf9 = ((sK0 ◇ sK1) ◇ sKf6) := superpose eq4138 eq858 -- superposition 858,4138
  have eq4208 : sK0 = sKf9 := superpose eq2755 eq4193 -- forward demodulation 4193,2755
  subsumption eq4208 eq22

end HNAllLaws

#print axioms HNAllLaws.Equation48272890_implies_Equation42323216
#print axioms HNAllLaws.Equation67958182_implies_Equation42323216
#print axioms HNAllLaws.Equation68185686_implies_Equation42323216
#print axioms HNAllLaws.Equation68189903_implies_Equation42323216
#print axioms HNAllLaws.Equation68189965_implies_Equation42323216
#print axioms HNAllLaws.Equation68189996_implies_Equation42323216
#print axioms HNAllLaws.Equation68653446_implies_Equation42323216
#print axioms HNAllLaws.Equation68653573_implies_Equation42323216
#print axioms HNAllLaws.Equation68653719_implies_Equation42323216
#print axioms HNAllLaws.Equation69577454_implies_Equation42323216
