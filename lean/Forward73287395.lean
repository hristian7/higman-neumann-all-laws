import equational_theories.HNAllLaws.Laws
import equational_theories.Superposition
import Mathlib.Tactic.ByContra
import equational_theories.HNAllLaws.Recovery02

namespace HNAllLaws

theorem Equation73287395_implies_Equation42323216 (G : Type*) [Magma G]
    (h : Equation73287395 G) : Equation42323216 G := by
  have hTarget : Equation73300470 G := by
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, sK2, sK3, sK4, nh⟩ := nh
    let sKf5 : G := (sK1 ◇ sK1)
    let sKf6 : G := (sK2 ◇ sK3)
    let sKf7 : G := (sKf6 ◇ sK4)
    let sKf8 : G := (sK3 ◇ sK2)
    let sKf9 : G := (sK0 ◇ sKf8)
    let sKf10 : G := (sKf9 ◇ sK4)
    let sKf11 : G := (sKf7 ◇ sKf10)
    let sKf12 : G := (sKf5 ◇ sKf11)
    have eq6 : sK0 ≠ ((sK1 ◇ sK1) ◇ (((sK2 ◇ sK3) ◇ sK4) ◇ ((sK0 ◇ (sK3 ◇ sK2)) ◇ sK4))) := mod_symm nh
    have eq7 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X2) ◇ X3) ◇ ((X0 ◇ (X2 ◇ X0)) ◇ X3))) = X0 := mod_symm (h ..)
    have eq8 : sKf5 = (sK1 ◇ sK1) := rfl -- local definition 8
    have eq9 : (sK1 ◇ sK1) = sKf5 := mod_symm (eq8 ..) -- reorient equations 8
    have eq10 : sKf6 = (sK2 ◇ sK3) := rfl -- local definition 10
    have eq11 : (sK2 ◇ sK3) = sKf6 := mod_symm (eq10 ..) -- reorient equations 10
    have eq12 : sKf7 = (sKf6 ◇ sK4) := rfl -- local definition 12
    have eq13 : (sKf6 ◇ sK4) = sKf7 := mod_symm (eq12 ..) -- reorient equations 12
    have eq14 : sKf8 = (sK3 ◇ sK2) := rfl -- local definition 14
    have eq15 : (sK3 ◇ sK2) = sKf8 := mod_symm (eq14 ..) -- reorient equations 14
    have eq16 : sKf9 = (sK0 ◇ sKf8) := rfl -- local definition 16
    have eq17 : (sK0 ◇ sKf8) = sKf9 := mod_symm (eq16 ..) -- reorient equations 16
    have eq18 : sKf10 = (sKf9 ◇ sK4) := rfl -- local definition 18
    have eq19 : (sKf9 ◇ sK4) = sKf10 := mod_symm (eq18 ..) -- reorient equations 18
    have eq20 : sKf11 = (sKf7 ◇ sKf10) := rfl -- local definition 20
    have eq21 : (sKf7 ◇ sKf10) = sKf11 := mod_symm (eq20 ..) -- reorient equations 20
    have eq22 : sKf12 = (sKf5 ◇ sKf11) := rfl -- local definition 22
    have eq23 : (sKf5 ◇ sKf11) = sKf12 := mod_symm (eq22 ..) -- reorient equations 22
    have eq24 : sK0 ≠ sKf12 := mod_symm eq6 -- definition folding 6,23,21,19,17,15,13,11,9
    have eq25 (X0 X1 X2 : G) : (sKf5 ◇ (((X0 ◇ X1) ◇ X2) ◇ ((X0 ◇ (X1 ◇ X0)) ◇ X2))) = X0 := superpose eq9 eq7 -- superposition 7,9
    have eq26 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X3) = ((X5 ◇ X5) ◇ ((X0 ◇ X4) ◇ (((X3 ◇ X3) ◇ ((((X0 ◇ X2) ◇ X1) ◇ ((X0 ◇ (X2 ◇ X0)) ◇ X1)) ◇ (X3 ◇ X3))) ◇ X4))) := superpose eq7 eq7 -- superposition 7,7
    have eq27 (X0 X1 : G) : sK0 = ((X1 ◇ X1) ◇ ((sKf9 ◇ X0) ◇ ((sK0 ◇ (sKf8 ◇ sK0)) ◇ X0))) := superpose eq17 eq7 -- superposition 7,17
    have eq28 (X0 X1 : G) : sK1 = ((X1 ◇ X1) ◇ ((sKf5 ◇ X0) ◇ ((sK1 ◇ sKf5) ◇ X0))) := superpose eq9 eq7 -- superposition 7,9
    have eq29 (X0 X1 : G) : sK2 = ((X1 ◇ X1) ◇ ((sKf6 ◇ X0) ◇ ((sK2 ◇ (sK3 ◇ sK2)) ◇ X0))) := superpose eq11 eq7 -- superposition 7,11
    have eq30 (X0 X1 : G) : sK3 = ((X1 ◇ X1) ◇ ((sKf8 ◇ X0) ◇ ((sK3 ◇ (sK2 ◇ sK3)) ◇ X0))) := superpose eq15 eq7 -- superposition 7,15
    have eq31 (X0 X1 : G) : sKf5 = ((X1 ◇ X1) ◇ ((sKf12 ◇ X0) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X0))) := superpose eq23 eq7 -- superposition 7,23
    have eq35 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ (X0 ◇ ((X3 ◇ (X3 ◇ X3)) ◇ (((X0 ◇ X2) ◇ X1) ◇ ((X0 ◇ (X2 ◇ X0)) ◇ X1))))) = X3 := superpose eq7 eq7 -- superposition 7,7
    have eq36 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X2) ◇ X1) ◇ ((X0 ◇ (X2 ◇ X0)) ◇ X1)) = ((X5 ◇ X5) ◇ ((((((X0 ◇ X2) ◇ X1) ◇ ((X0 ◇ (X2 ◇ X0)) ◇ X1)) ◇ (X3 ◇ X3)) ◇ X4) ◇ (((((X0 ◇ X2) ◇ X1) ◇ ((X0 ◇ (X2 ◇ X0)) ◇ X1)) ◇ X0) ◇ X4))) := superpose eq7 eq7 -- superposition 7,7
    have eq43 (X0 X1 : G) : sK3 = ((X1 ◇ X1) ◇ ((sKf8 ◇ X0) ◇ ((sK3 ◇ sKf6) ◇ X0))) := superpose eq11 eq30 -- forward demodulation 30,11
    have eq44 (X0 X1 : G) : sK2 = ((X1 ◇ X1) ◇ ((sKf6 ◇ X0) ◇ ((sK2 ◇ sKf8) ◇ X0))) := superpose eq15 eq29 -- forward demodulation 29,15
    have eq45 (X0 : G) : sK1 = (sKf5 ◇ ((sKf5 ◇ X0) ◇ ((sK1 ◇ sKf5) ◇ X0))) := superpose eq9 eq28 -- superposition 28,9
    have eq46 (X0 : G) : sK1 = ((X0 ◇ X0) ◇ (sKf12 ◇ ((sK1 ◇ sKf5) ◇ sKf11))) := superpose eq23 eq28 -- superposition 28,23
    have eq56 : sK1 = (sKf5 ◇ (sKf12 ◇ ((sK1 ◇ sKf5) ◇ sKf11))) := superpose eq23 eq45 -- superposition 45,23
    have eq64 (X0 X1 : G) : sKf5 = ((X1 ◇ X1) ◇ ((sK1 ◇ X0) ◇ ((sKf5 ◇ ((sKf12 ◇ ((sK1 ◇ sKf5) ◇ sKf11)) ◇ sKf5)) ◇ X0))) := superpose eq56 eq7 -- superposition 7,56
    have eq73 (X0 : G) : sK2 = (sKf5 ◇ ((sKf6 ◇ X0) ◇ ((sK2 ◇ sKf8) ◇ X0))) := superpose eq9 eq44 -- superposition 44,9
    have eq98 (X0 : G) : sK0 = (sKf5 ◇ ((sKf9 ◇ X0) ◇ ((sK0 ◇ (sKf8 ◇ sK0)) ◇ X0))) := superpose eq17 eq25 -- superposition 25,17
    have eq102 (X0 : G) : sKf5 = (sKf5 ◇ ((sKf12 ◇ X0) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X0))) := superpose eq23 eq25 -- superposition 25,23
    have eq105 (X0 : G) : sKf5 = (sKf5 ◇ ((sK1 ◇ X0) ◇ ((sKf5 ◇ ((sKf12 ◇ ((sK1 ◇ sKf5) ◇ sKf11)) ◇ sKf5)) ◇ X0))) := superpose eq56 eq25 -- superposition 25,56
    have eq116 (X0 : G) : (sKf5 ◇ (sK1 ◇ ((X0 ◇ (X0 ◇ X0)) ◇ (sKf12 ◇ ((sK1 ◇ sKf5) ◇ sKf11))))) = X0 := superpose eq46 eq25 -- superposition 25,46
    have eq124 (X0 : G) : sKf8 = (sKf5 ◇ (((sKf8 ◇ sK0) ◇ X0) ◇ ((sKf8 ◇ sKf9) ◇ X0))) := superpose eq17 eq25 -- superposition 25,17
    have eq125 (X0 : G) : sKf11 = (sKf5 ◇ (((sKf11 ◇ sKf5) ◇ X0) ◇ ((sKf11 ◇ sKf12) ◇ X0))) := superpose eq23 eq25 -- superposition 25,23
    have eq132 (X0 : G) : sK4 = (sKf5 ◇ (((sK4 ◇ sKf6) ◇ X0) ◇ ((sK4 ◇ sKf7) ◇ X0))) := superpose eq13 eq25 -- superposition 25,13
    have eq134 (X0 : G) : sK4 = (sKf5 ◇ (((sK4 ◇ sKf9) ◇ X0) ◇ ((sK4 ◇ sKf10) ◇ X0))) := superpose eq19 eq25 -- superposition 25,19
    have eq146 (X0 : G) : sK0 = ((X0 ◇ X0) ◇ (sKf10 ◇ ((sK0 ◇ (sKf8 ◇ sK0)) ◇ sK4))) := superpose eq19 eq27 -- superposition 27,19
    have eq172 (X0 X1 X2 : G) : ((sKf12 ◇ X0) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X0)) = ((X2 ◇ X2) ◇ (((((sKf12 ◇ X0) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X0)) ◇ sKf5) ◇ X1) ◇ ((((sKf12 ◇ X0) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X0)) ◇ sKf5) ◇ X1))) := superpose eq102 eq7 -- superposition 7,102
    have eq239 (X0 : G) : (sKf5 ◇ (sK0 ◇ ((X0 ◇ (X0 ◇ X0)) ◇ (sKf10 ◇ ((sK0 ◇ (sKf8 ◇ sK0)) ◇ sK4))))) = X0 := superpose eq146 eq25 -- superposition 25,146
    have eq455 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X1 ◇ ((X3 ◇ (X3 ◇ X3)) ◇ (sKf5 ◇ ((X1 ◇ (X1 ◇ X1)) ◇ ((sKf12 ◇ X0) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X0))))))) = X3 := superpose eq31 eq35 -- superposition 35,31
    have eq819 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((X4 ◇ X4) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((sKf5 ◇ ((X1 ◇ (X1 ◇ X1)) ◇ ((sKf12 ◇ X0) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X0)))) ◇ (X3 ◇ X3))) ◇ X2))) := superpose eq31 eq26 -- superposition 26,31
    have eq874 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X2) = ((X3 ◇ X3) ◇ ((((sKf12 ◇ X1) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X1)) ◇ X0) ◇ (((X2 ◇ X2) ◇ ((((((sKf12 ◇ X1) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X1)) ◇ sKf5) ◇ X4) ◇ ((((sKf12 ◇ X1) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X1)) ◇ sKf5) ◇ X4)) ◇ (X2 ◇ X2))) ◇ X0))) := superpose eq102 eq26 -- superposition 26,102
    have eq1421 (X0 X1 X2 : G) : ((sK1 ◇ X0) ◇ ((sKf5 ◇ ((sKf12 ◇ ((sK1 ◇ sKf5) ◇ sKf11)) ◇ sKf5)) ◇ X0)) = ((X2 ◇ X2) ◇ (((((sK1 ◇ X0) ◇ ((sKf5 ◇ ((sKf12 ◇ ((sK1 ◇ sKf5) ◇ sKf11)) ◇ sKf5)) ◇ X0)) ◇ sKf5) ◇ X1) ◇ ((((sK1 ◇ X0) ◇ ((sKf5 ◇ ((sKf12 ◇ ((sK1 ◇ sKf5) ◇ sKf11)) ◇ sKf5)) ◇ X0)) ◇ sKf5) ◇ X1))) := superpose eq105 eq7 -- superposition 7,105
    have eq1650 (X0 X1 X2 X3 : G) : (((((sK2 ◇ sKf8) ◇ (sK2 ◇ sKf8)) ◇ (sKf6 ◇ (sK2 ◇ sKf8))) ◇ X3) ◇ (sK2 ◇ X3)) = ((X2 ◇ X2) ◇ ((((((((sK2 ◇ sKf8) ◇ (sK2 ◇ sKf8)) ◇ (sKf6 ◇ (sK2 ◇ sKf8))) ◇ X3) ◇ (sK2 ◇ X3)) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((((((sK2 ◇ sKf8) ◇ (sK2 ◇ sKf8)) ◇ (sKf6 ◇ (sK2 ◇ sKf8))) ◇ X3) ◇ (sK2 ◇ X3)) ◇ ((sK2 ◇ sKf8) ◇ (sK2 ◇ sKf8))) ◇ X0))) := superpose eq44 eq36 -- superposition 36,44
    have eq1652 (X0 X1 X2 X3 : G) : (((((sK3 ◇ sKf6) ◇ (sK3 ◇ sKf6)) ◇ (sKf8 ◇ (sK3 ◇ sKf6))) ◇ X3) ◇ (sK3 ◇ X3)) = ((X2 ◇ X2) ◇ ((((((((sK3 ◇ sKf6) ◇ (sK3 ◇ sKf6)) ◇ (sKf8 ◇ (sK3 ◇ sKf6))) ◇ X3) ◇ (sK3 ◇ X3)) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((((((sK3 ◇ sKf6) ◇ (sK3 ◇ sKf6)) ◇ (sKf8 ◇ (sK3 ◇ sKf6))) ◇ X3) ◇ (sK3 ◇ X3)) ◇ ((sK3 ◇ sKf6) ◇ (sK3 ◇ sKf6))) ◇ X0))) := superpose eq43 eq36 -- superposition 36,43
    have eq1667 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1)) ◇ (((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1))) = ((X3 ◇ X3) ◇ (X4 ◇ (((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (((X4 ◇ X5) ◇ X6) ◇ ((X4 ◇ (X5 ◇ X4)) ◇ X6))))) := superpose eq36 eq35 -- superposition 35,36
    have eq1673 (X0 X1 X2 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1)) ◇ (((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1))) = (sKf5 ◇ (sK1 ◇ (((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (sKf12 ◇ ((sK1 ◇ sKf5) ◇ sKf11))))) := superpose eq36 eq116 -- superposition 116,36
    have eq1675 (X0 X1 X2 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1)) ◇ (((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1))) = (sKf5 ◇ (sK0 ◇ (((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (sKf10 ◇ ((sK0 ◇ (sKf8 ◇ sK0)) ◇ sK4))))) := superpose eq36 eq239 -- superposition 239,36
    have eq1677 (X0 X2 X3 X4 X5 X6 : G) : (((((X2 ◇ X2) ◇ X0) ◇ X3) ◇ (((X2 ◇ X2) ◇ (X0 ◇ (X2 ◇ X2))) ◇ X3)) ◇ (((X4 ◇ X6) ◇ X5) ◇ ((X4 ◇ (X6 ◇ X4)) ◇ X5))) = X4 := superpose eq36 eq7 -- superposition 7,36
    have eq1696 (X0 X2 X3 : G) : sK1 = (((((X2 ◇ X2) ◇ X0) ◇ X3) ◇ (((X2 ◇ X2) ◇ (X0 ◇ (X2 ◇ X2))) ◇ X3)) ◇ (sKf12 ◇ ((sK1 ◇ sKf5) ◇ sKf11))) := superpose eq36 eq46 -- superposition 46,36
    have eq1712 (X0 X2 X3 : G) : sK0 = (((((X2 ◇ X2) ◇ X0) ◇ X3) ◇ (((X2 ◇ X2) ◇ (X0 ◇ (X2 ◇ X2))) ◇ X3)) ◇ (sKf10 ◇ ((sK0 ◇ (sKf8 ◇ sK0)) ◇ sK4))) := superpose eq36 eq146 -- superposition 146,36
    have eq1739 (X0 X1 X2 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1)) ◇ (((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1))) = (sKf5 ◇ (sK0 ◇ sK0)) := superpose eq1712 eq1675 -- forward demodulation 1675,1712
    have eq1741 (X0 X1 X2 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1)) ◇ (((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1))) = (sKf5 ◇ (sK1 ◇ sK1)) := superpose eq1696 eq1673 -- forward demodulation 1673,1696
    have eq1747 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1)) ◇ (((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1))) = ((X3 ◇ X3) ◇ (X4 ◇ X4)) := superpose eq1677 eq1667 -- forward demodulation 1667,1677
    have eq1764 (X0 X1 X2 : G) : (sKf5 ◇ sKf5) = ((((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1)) ◇ (((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1))) ◇ X2)) ◇ (X1 ◇ X1))) := superpose eq9 eq1741 -- forward demodulation 1741,9
    have eq1770 (X3 X4 : G) : (sKf5 ◇ (sK0 ◇ sK0)) = ((X3 ◇ X3) ◇ (X4 ◇ X4)) := superpose eq1739 eq1747 -- forward demodulation 1747,1739
    have eq1780 : (sKf5 ◇ sKf5) = (sKf5 ◇ (sK0 ◇ sK0)) := superpose eq1764 eq1739 -- backward demodulation 1739,1764
    have eq1788 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((X3 ◇ X3) ◇ ((((sKf12 ◇ X1) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X1)) ◇ X0) ◇ (((X2 ◇ X2) ◇ (sKf5 ◇ (sK0 ◇ sK0))) ◇ X0))) := superpose eq1770 eq874 -- backward demodulation 874,1770
    have eq1790 (X0 : G) : ((sKf12 ◇ X0) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X0)) = (sKf5 ◇ (sK0 ◇ sK0)) := superpose eq1770 eq172 -- backward demodulation 172,1770
    have eq1791 (X0 : G) : ((sK1 ◇ X0) ◇ ((sKf5 ◇ ((sKf12 ◇ ((sK1 ◇ sKf5) ◇ sKf11)) ◇ sKf5)) ◇ X0)) = (sKf5 ◇ (sK0 ◇ sK0)) := superpose eq1770 eq1421 -- backward demodulation 1421,1770
    have eq1798 (X3 X4 : G) : (sKf5 ◇ sKf5) = ((X3 ◇ X3) ◇ (X4 ◇ X4)) := superpose eq1780 eq1770 -- backward demodulation 1770,1780
    have eq1806 (X0 : G) : ((sK1 ◇ X0) ◇ ((sKf5 ◇ ((sKf12 ◇ ((sK1 ◇ sKf5) ◇ sKf11)) ◇ sKf5)) ◇ X0)) = (sKf5 ◇ sKf5) := superpose eq1780 eq1791 -- forward demodulation 1791,1780
    have eq1807 (X0 : G) : ((sKf12 ◇ X0) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X0)) = (sKf5 ◇ sKf5) := superpose eq1780 eq1790 -- forward demodulation 1790,1780
    have eq1809 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((X3 ◇ X3) ◇ ((((sKf12 ◇ X1) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X1)) ◇ X0) ◇ (((X2 ◇ X2) ◇ (sKf5 ◇ sKf5)) ◇ X0))) := superpose eq1780 eq1788 -- forward demodulation 1788,1780
    have eq1816 (X1 : G) : sKf5 = ((X1 ◇ X1) ◇ (sKf5 ◇ sKf5)) := superpose eq1806 eq64 -- backward demodulation 64,1806
    have eq1853 (X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X1 ◇ ((X3 ◇ (X3 ◇ X3)) ◇ (sKf5 ◇ ((X1 ◇ (X1 ◇ X1)) ◇ (sKf5 ◇ sKf5)))))) = X3 := superpose eq1807 eq455 -- backward demodulation 455,1807
    have eq1862 (X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((X4 ◇ X4) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((sKf5 ◇ ((X1 ◇ (X1 ◇ X1)) ◇ (sKf5 ◇ sKf5))) ◇ (X3 ◇ X3))) ◇ X2))) := superpose eq1807 eq819 -- backward demodulation 819,1807
    have eq1909 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((X3 ◇ X3) ◇ ((((sKf12 ◇ X1) ◇ ((sKf5 ◇ (sKf11 ◇ sKf5)) ◇ X1)) ◇ X0) ◇ ((sKf5 ◇ sKf5) ◇ X0))) := superpose eq1798 eq1809 -- forward demodulation 1809,1798
    have eq1926 : sKf5 = (sKf5 ◇ sKf5) := superpose eq1798 eq1816 -- forward demodulation 1816,1798
    have eq1958 (X0 X2 X3 : G) : (X2 ◇ X2) = ((X3 ◇ X3) ◇ (((sKf5 ◇ sKf5) ◇ X0) ◇ ((sKf5 ◇ sKf5) ◇ X0))) := superpose eq1807 eq1909 -- forward demodulation 1909,1807
    have eq1978 (X3 X4 : G) : sKf5 = ((X3 ◇ X3) ◇ (X4 ◇ X4)) := superpose eq1926 eq1798 -- backward demodulation 1798,1926
    have eq1997 (X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X1 ◇ ((X3 ◇ (X3 ◇ X3)) ◇ (sKf5 ◇ ((X1 ◇ (X1 ◇ X1)) ◇ sKf5))))) = X3 := superpose eq1926 eq1853 -- backward demodulation 1853,1926
    have eq1999 (X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((X4 ◇ X4) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((sKf5 ◇ ((X1 ◇ (X1 ◇ X1)) ◇ sKf5)) ◇ (X3 ◇ X3))) ◇ X2))) := superpose eq1926 eq1862 -- backward demodulation 1862,1926
    have eq2052 (X0 X2 X3 : G) : (X2 ◇ X2) = ((X3 ◇ X3) ◇ ((sKf5 ◇ X0) ◇ (sKf5 ◇ X0))) := superpose eq1926 eq1958 -- forward demodulation 1958,1926
    have eq2083 (X2 : G) : sKf5 = (X2 ◇ X2) := superpose eq1978 eq2052 -- forward demodulation 2052,1978
    have eq3312 (X0 X2 X3 : G) : (((((sK2 ◇ sKf8) ◇ (sK2 ◇ sKf8)) ◇ (sKf6 ◇ (sK2 ◇ sKf8))) ◇ X3) ◇ (sK2 ◇ X3)) = ((X2 ◇ X2) ◇ ((((((((sK2 ◇ sKf8) ◇ (sK2 ◇ sKf8)) ◇ (sKf6 ◇ (sK2 ◇ sKf8))) ◇ X3) ◇ (sK2 ◇ X3)) ◇ sKf5) ◇ X0) ◇ (((((((sK2 ◇ sKf8) ◇ (sK2 ◇ sKf8)) ◇ (sKf6 ◇ (sK2 ◇ sKf8))) ◇ X3) ◇ (sK2 ◇ X3)) ◇ ((sK2 ◇ sKf8) ◇ (sK2 ◇ sKf8))) ◇ X0))) := superpose eq2083 eq1650 -- backward demodulation 1650,2083
    have eq3314 (X0 X2 X3 : G) : (((((sK3 ◇ sKf6) ◇ (sK3 ◇ sKf6)) ◇ (sKf8 ◇ (sK3 ◇ sKf6))) ◇ X3) ◇ (sK3 ◇ X3)) = ((X2 ◇ X2) ◇ ((((((((sK3 ◇ sKf6) ◇ (sK3 ◇ sKf6)) ◇ (sKf8 ◇ (sK3 ◇ sKf6))) ◇ X3) ◇ (sK3 ◇ X3)) ◇ sKf5) ◇ X0) ◇ (((((((sK3 ◇ sKf6) ◇ (sK3 ◇ sKf6)) ◇ (sKf8 ◇ (sK3 ◇ sKf6))) ◇ X3) ◇ (sK3 ◇ X3)) ◇ ((sK3 ◇ sKf6) ◇ (sK3 ◇ sKf6))) ◇ X0))) := superpose eq2083 eq1652 -- backward demodulation 1652,2083
    have eq3381 (X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X1 ◇ ((X3 ◇ (X3 ◇ X3)) ◇ (sKf5 ◇ ((X1 ◇ sKf5) ◇ sKf5))))) = X3 := superpose eq2083 eq1997 -- backward demodulation 1997,2083
    have eq3383 (X1 X2 X3 X4 : G) : (X3 ◇ X3) = ((X4 ◇ X4) ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ ((sKf5 ◇ ((X1 ◇ sKf5) ◇ sKf5)) ◇ (X3 ◇ X3))) ◇ X2))) := superpose eq2083 eq1999 -- backward demodulation 1999,2083
    have eq3458 (X1 X2 X4 : G) : sKf5 = ((X4 ◇ X4) ◇ ((X1 ◇ X2) ◇ ((sKf5 ◇ ((sKf5 ◇ ((X1 ◇ sKf5) ◇ sKf5)) ◇ sKf5)) ◇ X2))) := superpose eq2083 eq3383 -- forward demodulation 3383,2083
    have eq3460 (X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (X1 ◇ ((X3 ◇ sKf5) ◇ (sKf5 ◇ ((X1 ◇ sKf5) ◇ sKf5))))) = X3 := superpose eq2083 eq3381 -- forward demodulation 3381,2083
    have eq3498 (X0 X2 X3 : G) : (((sKf5 ◇ (sKf8 ◇ (sK3 ◇ sKf6))) ◇ X3) ◇ (sK3 ◇ X3)) = ((X2 ◇ X2) ◇ ((((((sKf5 ◇ (sKf8 ◇ (sK3 ◇ sKf6))) ◇ X3) ◇ (sK3 ◇ X3)) ◇ sKf5) ◇ X0) ◇ (((((sKf5 ◇ (sKf8 ◇ (sK3 ◇ sKf6))) ◇ X3) ◇ (sK3 ◇ X3)) ◇ sKf5) ◇ X0))) := superpose eq2083 eq3314 -- forward demodulation 3314,2083
    have eq3500 (X0 X2 X3 : G) : (((sKf5 ◇ (sKf6 ◇ (sK2 ◇ sKf8))) ◇ X3) ◇ (sK2 ◇ X3)) = ((X2 ◇ X2) ◇ ((((((sKf5 ◇ (sKf6 ◇ (sK2 ◇ sKf8))) ◇ X3) ◇ (sK2 ◇ X3)) ◇ sKf5) ◇ X0) ◇ (((((sKf5 ◇ (sKf6 ◇ (sK2 ◇ sKf8))) ◇ X3) ◇ (sK2 ◇ X3)) ◇ sKf5) ◇ X0))) := superpose eq2083 eq3312 -- forward demodulation 3312,2083
    have eq4477 (X1 X2 : G) : sKf5 = (sKf5 ◇ ((X1 ◇ X2) ◇ ((sKf5 ◇ ((sKf5 ◇ ((X1 ◇ sKf5) ◇ sKf5)) ◇ sKf5)) ◇ X2))) := superpose eq2083 eq3458 -- forward demodulation 3458,2083
    have eq4479 (X1 X3 : G) : (sKf5 ◇ (X1 ◇ ((X3 ◇ sKf5) ◇ (sKf5 ◇ ((X1 ◇ sKf5) ◇ sKf5))))) = X3 := superpose eq2083 eq3460 -- forward demodulation 3460,2083
    have eq4503 (X2 X3 : G) : ((X2 ◇ X2) ◇ sKf5) = (((sKf5 ◇ (sKf8 ◇ (sK3 ◇ sKf6))) ◇ X3) ◇ (sK3 ◇ X3)) := superpose eq2083 eq3498 -- forward demodulation 3498,2083
    have eq4505 (X2 X3 : G) : ((X2 ◇ X2) ◇ sKf5) = (((sKf5 ◇ (sKf6 ◇ (sK2 ◇ sKf8))) ◇ X3) ◇ (sK2 ◇ X3)) := superpose eq2083 eq3500 -- forward demodulation 3500,2083
    have eq5085 (X3 : G) : (sKf5 ◇ sKf5) = (((sKf5 ◇ (sKf8 ◇ (sK3 ◇ sKf6))) ◇ X3) ◇ (sK3 ◇ X3)) := superpose eq2083 eq4503 -- forward demodulation 4503,2083
    have eq5087 (X3 : G) : (sKf5 ◇ sKf5) = (((sKf5 ◇ (sKf6 ◇ (sK2 ◇ sKf8))) ◇ X3) ◇ (sK2 ◇ X3)) := superpose eq2083 eq4505 -- forward demodulation 4505,2083
    have eq5291 (X3 : G) : sKf5 = (((sKf5 ◇ (sKf8 ◇ (sK3 ◇ sKf6))) ◇ X3) ◇ (sK3 ◇ X3)) := superpose eq2083 eq5085 -- forward demodulation 5085,2083
    have eq5293 (X3 : G) : sKf5 = (((sKf5 ◇ (sKf6 ◇ (sK2 ◇ sKf8))) ◇ X3) ◇ (sK2 ◇ X3)) := superpose eq2083 eq5087 -- forward demodulation 5087,2083
    have eq5871 (X0 X1 : G) : (sKf5 ◇ ((sKf5 ◇ X0) ◇ ((X1 ◇ sKf5) ◇ X0))) = X1 := superpose eq2083 eq25 -- superposition 25,2083
    have eq5872 : sK0 = (sKf5 ◇ ((sKf9 ◇ (sK0 ◇ (sKf8 ◇ sK0))) ◇ sKf5)) := superpose eq2083 eq98 -- superposition 98,2083
    have eq5878 : sKf11 = (sKf5 ◇ (sKf5 ◇ ((sKf11 ◇ sKf12) ◇ (sKf11 ◇ sKf5)))) := superpose eq2083 eq125 -- superposition 125,2083
    have eq5881 : sK4 = (sKf5 ◇ (((sK4 ◇ sKf6) ◇ (sK4 ◇ sKf7)) ◇ sKf5)) := superpose eq2083 eq132 -- superposition 132,2083
    have eq5886 : sK4 = (sKf5 ◇ (((sK4 ◇ sKf9) ◇ (sK4 ◇ sKf10)) ◇ sKf5)) := superpose eq2083 eq134 -- superposition 134,2083
    have eq5889 (X0 X1 : G) : (sKf5 ◇ (sKf5 ◇ ((X0 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)))) = X0 := superpose eq2083 eq25 -- superposition 25,2083
    have eq5890 (X0 X1 : G) : (sKf5 ◇ (((X0 ◇ X1) ◇ (X0 ◇ (X1 ◇ X0))) ◇ sKf5)) = X0 := superpose eq2083 eq25 -- superposition 25,2083
    have eq5892 : sK2 = (sKf5 ◇ (sKf5 ◇ ((sK2 ◇ sKf8) ◇ sKf6))) := superpose eq2083 eq73 -- superposition 73,2083
    have eq5965 (X0 : G) : (sKf5 ◇ (sKf12 ◇ ((X0 ◇ sKf5) ◇ sKf11))) = X0 := superpose eq23 eq5871 -- superposition 5871,23
    have eq5992 : (sKf5 ◇ (sKf8 ◇ (sK3 ◇ sKf6))) = (sKf5 ◇ ((sKf5 ◇ (sK3 ◇ sKf5)) ◇ sKf5)) := superpose eq5291 eq5871 -- superposition 5871,5291
    have eq5993 (X0 : G) : (sKf5 ◇ ((sKf5 ◇ (X0 ◇ sKf5)) ◇ sKf5)) = X0 := superpose eq2083 eq5871 -- superposition 5871,2083
    have eq5996 (X1 X2 : G) : sKf5 = (sKf5 ◇ ((X1 ◇ X2) ◇ ((X1 ◇ sKf5) ◇ X2))) := superpose eq5993 eq4477 -- backward demodulation 4477,5993
    have eq5999 : sK3 = (sKf5 ◇ (sKf8 ◇ (sK3 ◇ sKf6))) := superpose eq5993 eq5992 -- forward demodulation 5992,5993
    have eq6264 (X0 X1 X2 : G) : ((X1 ◇ X0) ◇ ((X1 ◇ sKf5) ◇ X0)) = (sKf5 ◇ (((((X1 ◇ X0) ◇ ((X1 ◇ sKf5) ◇ X0)) ◇ sKf5) ◇ X2) ◇ ((((X1 ◇ X0) ◇ ((X1 ◇ sKf5) ◇ X0)) ◇ sKf5) ◇ X2))) := superpose eq5996 eq25 -- superposition 25,5996
    have eq6265 (X0 X1 : G) : (sKf5 ◇ sKf5) = ((X1 ◇ X0) ◇ ((X1 ◇ sKf5) ◇ X0)) := superpose eq2083 eq6264 -- forward demodulation 6264,2083
    have eq6269 (X0 X1 : G) : sKf5 = ((X1 ◇ X0) ◇ ((X1 ◇ sKf5) ◇ X0)) := superpose eq2083 eq6265 -- forward demodulation 6265,2083
    have eq6329 : (sKf5 ◇ (sKf6 ◇ (sK2 ◇ sKf8))) = (sKf5 ◇ ((sKf5 ◇ (sK2 ◇ sKf5)) ◇ sKf5)) := superpose eq5293 eq5871 -- superposition 5871,5293
    have eq6334 : sK2 = (sKf5 ◇ (sKf6 ◇ (sK2 ◇ sKf8))) := superpose eq5993 eq6329 -- forward demodulation 6329,5993
    have eq6439 (X0 : G) : (sKf5 ◇ ((sKf5 ◇ ((X0 ◇ sKf5) ◇ sKf5)) ◇ sKf5)) = X0 := superpose eq6269 eq5871 -- superposition 5871,6269
    have eq6444 (X0 : G) : (X0 ◇ sKf5) = X0 := superpose eq5993 eq6439 -- forward demodulation 6439,5993
    have eq6552 (X1 X3 : G) : (sKf5 ◇ (X1 ◇ (X3 ◇ (sKf5 ◇ ((X1 ◇ sKf5) ◇ sKf5))))) = X3 := superpose eq6444 eq4479 -- backward demodulation 4479,6444
    have eq6637 (X0 X1 : G) : (sKf5 ◇ ((sKf5 ◇ X0) ◇ (X1 ◇ X0))) = X1 := superpose eq6444 eq5871 -- backward demodulation 5871,6444
    have eq6638 (X0 : G) : (sKf5 ◇ (sKf12 ◇ (X0 ◇ sKf11))) = X0 := superpose eq6444 eq5965 -- backward demodulation 5965,6444
    have eq6644 (X0 : G) : (sKf5 ◇ ((sKf5 ◇ X0) ◇ sKf5)) = X0 := superpose eq6444 eq5993 -- backward demodulation 5993,6444
    have eq6738 (X0 X1 : G) : (sKf5 ◇ ((X0 ◇ X1) ◇ (X0 ◇ (X1 ◇ X0)))) = X0 := superpose eq6444 eq5890 -- backward demodulation 5890,6444
    have eq6881 : sK0 = (sKf5 ◇ (sKf9 ◇ (sK0 ◇ (sKf8 ◇ sK0)))) := superpose eq6444 eq5872 -- backward demodulation 5872,6444
    have eq6925 : sK4 = (sKf5 ◇ ((sK4 ◇ sKf9) ◇ (sK4 ◇ sKf10))) := superpose eq6444 eq5886 -- backward demodulation 5886,6444
    have eq6926 : sK4 = (sKf5 ◇ ((sK4 ◇ sKf6) ◇ (sK4 ◇ sKf7))) := superpose eq6444 eq5881 -- backward demodulation 5881,6444
    have eq6976 : sKf11 = (sKf5 ◇ (sKf5 ◇ ((sKf11 ◇ sKf12) ◇ sKf11))) := superpose eq6444 eq5878 -- backward demodulation 5878,6444
    have eq7262 (X0 : G) : (sKf5 ◇ (sKf5 ◇ X0)) = X0 := superpose eq6444 eq6644 -- forward demodulation 6644,6444
    have eq7353 (X1 X3 : G) : (sKf5 ◇ (X1 ◇ (X3 ◇ (sKf5 ◇ (X1 ◇ sKf5))))) = X3 := superpose eq6444 eq6552 -- forward demodulation 6552,6444
    have eq7568 (X0 X1 : G) : ((X0 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X0 := superpose eq7262 eq5889 -- backward demodulation 5889,7262
    have eq7573 : sK2 = ((sK2 ◇ sKf8) ◇ sKf6) := superpose eq7262 eq5892 -- backward demodulation 5892,7262
    have eq7579 : sKf11 = ((sKf11 ◇ sKf12) ◇ sKf11) := superpose eq7262 eq6976 -- backward demodulation 6976,7262
    have eq7651 (X1 X3 : G) : (sKf5 ◇ (X1 ◇ (X3 ◇ (sKf5 ◇ X1)))) = X3 := superpose eq6444 eq7353 -- forward demodulation 7353,6444
    have eq7927 (X0 : G) : sKf6 = (sKf5 ◇ (((sKf6 ◇ (sK2 ◇ sKf8)) ◇ X0) ◇ ((sKf6 ◇ sK2) ◇ X0))) := superpose eq7573 eq25 -- superposition 25,7573
    have eq7931 (X0 : G) : (sKf5 ◇ (sKf11 ◇ (X0 ◇ sKf12))) = X0 := superpose eq23 eq7651 -- superposition 7651,23
    have eq7984 (X0 : G) : sKf11 = (sKf5 ◇ (((sKf11 ◇ (sKf11 ◇ sKf12)) ◇ X0) ◇ ((sKf11 ◇ sKf11) ◇ X0))) := superpose eq7579 eq25 -- superposition 25,7579
    have eq7985 (X0 : G) : sKf11 = (sKf5 ◇ (((sKf11 ◇ (sKf11 ◇ sKf12)) ◇ X0) ◇ (sKf5 ◇ X0))) := superpose eq2083 eq7984 -- forward demodulation 7984,2083
    have eq7986 : sKf11 = (sKf5 ◇ sKf12) := superpose eq23 eq7262 -- superposition 7262,23
    have eq7987 (X0 X1 : G) : (sKf5 ◇ X1) = (X0 ◇ (X1 ◇ (sKf5 ◇ X0))) := superpose eq7651 eq7262 -- superposition 7262,7651
    have eq7988 (X0 X1 X2 : G) : (sKf5 ◇ X1) = (((X1 ◇ X2) ◇ X0) ◇ ((X1 ◇ (X2 ◇ X1)) ◇ X0)) := superpose eq25 eq7262 -- superposition 7262,25
    have eq7999 (X0 : G) : (((sKf8 ◇ sK0) ◇ X0) ◇ ((sKf8 ◇ sKf9) ◇ X0)) = (sKf5 ◇ sKf8) := superpose eq124 eq7262 -- superposition 7262,124
    have eq8002 : (sKf6 ◇ (sK2 ◇ sKf8)) = (sKf5 ◇ sK2) := superpose eq6334 eq7262 -- superposition 7262,6334
    have eq8003 : (sKf8 ◇ (sK3 ◇ sKf6)) = (sKf5 ◇ sK3) := superpose eq5999 eq7262 -- superposition 7262,5999
    have eq8018 (X0 : G) : sKf6 = (sKf5 ◇ (((sKf5 ◇ sK2) ◇ X0) ◇ ((sKf6 ◇ sK2) ◇ X0))) := superpose eq8002 eq7927 -- backward demodulation 7927,8002
    have eq8390 (X0 : G) : (sKf5 ◇ X0) = (sKf11 ◇ (X0 ◇ sKf12)) := superpose eq7931 eq7262 -- superposition 7262,7931
    have eq8392 (X0 : G) : sKf11 = (sKf5 ◇ (((sKf5 ◇ sKf11) ◇ X0) ◇ (sKf5 ◇ X0))) := superpose eq8390 eq7985 -- backward demodulation 7985,8390
    have eq8397 (X0 : G) : sKf11 = (sKf5 ◇ ((sKf12 ◇ X0) ◇ (sKf5 ◇ X0))) := superpose eq23 eq8392 -- forward demodulation 8392,23
    have eq8438 (X0 : G) : (sKf5 ◇ X0) = (sKf12 ◇ (X0 ◇ sKf11)) := superpose eq6638 eq7262 -- superposition 7262,6638
    have eq8555 : sK0 = (sKf5 ◇ ((sKf5 ◇ sKf8) ◇ sKf9)) := superpose eq17 eq6637 -- superposition 6637,17
    have eq8560 : sKf7 = (sKf5 ◇ ((sKf5 ◇ sKf10) ◇ sKf11)) := superpose eq21 eq6637 -- superposition 6637,21
    have eq8566 (X0 X1 : G) : (sKf5 ◇ X1) = ((sKf5 ◇ X0) ◇ (X1 ◇ X0)) := superpose eq6637 eq7262 -- superposition 7262,6637
    have eq8583 : (sKf5 ◇ sK0) = ((sKf5 ◇ sKf8) ◇ sKf9) := superpose eq8555 eq7262 -- superposition 7262,8555
    have eq8591 : (sKf5 ◇ sKf7) = ((sKf5 ◇ sKf10) ◇ sKf11) := superpose eq8560 eq7262 -- superposition 7262,8560
    have eq8635 : (sKf5 ◇ (sKf5 ◇ sKf10)) = (sKf12 ◇ (sKf5 ◇ sKf7)) := superpose eq8591 eq8438 -- superposition 8438,8591
    have eq8636 : sKf10 = (sKf12 ◇ (sKf5 ◇ sKf7)) := superpose eq7262 eq8635 -- forward demodulation 8635,7262
    have eq8637 : (sKf9 ◇ (sK0 ◇ (sKf8 ◇ sK0))) = (sKf5 ◇ sK0) := superpose eq6881 eq7262 -- superposition 7262,6881
    have eq8639 : ((sK4 ◇ sKf9) ◇ (sK4 ◇ sKf10)) = (sKf5 ◇ sK4) := superpose eq6925 eq7262 -- superposition 7262,6925
    have eq8745 : ((sK4 ◇ sKf6) ◇ (sK4 ◇ sKf7)) = (sKf5 ◇ sK4) := superpose eq6926 eq7262 -- superposition 7262,6926
    have eq8757 (X0 X1 : G) : (X0 ◇ X1) = (((X0 ◇ X1) ◇ X0) ◇ ((X0 ◇ X1) ◇ (X0 ◇ (X1 ◇ X0)))) := superpose eq7568 eq7568 -- superposition 7568,7568
    have eq8914 (X0 : G) : (sKf5 ◇ sKf11) = ((sKf12 ◇ X0) ◇ (sKf5 ◇ X0)) := superpose eq8397 eq7262 -- superposition 7262,8397
    have eq8915 (X0 : G) : sKf12 = ((sKf12 ◇ X0) ◇ (sKf5 ◇ X0)) := superpose eq23 eq8914 -- forward demodulation 8914,23
    have eq8964 (X0 : G) : sKf12 = ((sKf12 ◇ (sKf5 ◇ X0)) ◇ X0) := superpose eq7262 eq8915 -- superposition 8915,7262
    have eq8997 (X0 : G) : ((X0 ◇ sKf12) ◇ (X0 ◇ (sKf12 ◇ (sKf5 ◇ X0)))) = X0 := superpose eq8964 eq7568 -- superposition 7568,8964
    have eq8998 (X0 : G) : ((X0 ◇ sKf12) ◇ (sKf5 ◇ sKf12)) = X0 := superpose eq7987 eq8997 -- forward demodulation 8997,7987
    have eq9004 (X0 : G) : ((X0 ◇ sKf12) ◇ sKf11) = X0 := superpose eq7986 eq8998 -- forward demodulation 8998,7986
    have eq9371 (X0 X1 : G) : (sKf5 ◇ (sKf5 ◇ X0)) = ((sKf5 ◇ (X1 ◇ X0)) ◇ (sKf5 ◇ X1)) := superpose eq8566 eq8566 -- superposition 8566,8566
    have eq9388 : (sKf5 ◇ sKf6) = ((sKf5 ◇ (sK2 ◇ sKf8)) ◇ (sKf5 ◇ sK2)) := superpose eq8002 eq8566 -- superposition 8566,8002
    have eq9391 : (sKf5 ◇ sKf8) = ((sKf5 ◇ (sK3 ◇ sKf6)) ◇ (sKf5 ◇ sK3)) := superpose eq8003 eq8566 -- superposition 8566,8003
    have eq9409 (X0 X1 : G) : ((sKf5 ◇ (X1 ◇ X0)) ◇ (sKf5 ◇ X1)) = X0 := superpose eq7262 eq9371 -- forward demodulation 9371,7262
    have eq9415 : sKf8 = (sKf5 ◇ sKf6) := superpose eq9409 eq9388 -- backward demodulation 9388,9409
    have eq9416 : sKf6 = (sKf5 ◇ sKf8) := superpose eq9409 eq9391 -- backward demodulation 9391,9409
    have eq9417 (X0 : G) : sKf6 = (((sKf8 ◇ sK0) ◇ X0) ◇ ((sKf8 ◇ sKf9) ◇ X0)) := superpose eq9416 eq7999 -- backward demodulation 7999,9416
    have eq9418 : (sKf5 ◇ sK0) = (sKf6 ◇ sKf9) := superpose eq9416 eq8583 -- backward demodulation 8583,9416
    have eq9456 (X0 : G) : (sKf5 ◇ X0) = (sKf8 ◇ (X0 ◇ sKf6)) := superpose eq9415 eq8566 -- superposition 8566,9415
    have eq9700 (X0 X1 : G) : (sKf5 ◇ X0) = ((X0 ◇ X1) ◇ (X0 ◇ (X1 ◇ X0))) := superpose eq6738 eq7262 -- superposition 7262,6738
    have eq9709 (X0 X1 : G) : (X0 ◇ X1) = (((X0 ◇ X1) ◇ X0) ◇ (sKf5 ◇ X0)) := superpose eq9700 eq8757 -- backward demodulation 8757,9700
    have eq10028 : (sKf5 ◇ sKf9) = ((sKf5 ◇ (sK0 ◇ (sKf8 ◇ sK0))) ◇ (sKf5 ◇ sK0)) := superpose eq8637 eq8566 -- superposition 8566,8637
    have eq10029 : (sKf8 ◇ sK0) = (sKf5 ◇ sKf9) := superpose eq9409 eq10028 -- forward demodulation 10028,9409
    have eq10039 (X0 : G) : sKf6 = (((sKf5 ◇ sKf9) ◇ X0) ◇ ((sKf8 ◇ sKf9) ◇ X0)) := superpose eq10029 eq9417 -- backward demodulation 9417,10029
    have eq10046 : (sKf5 ◇ sKf8) = ((sKf5 ◇ sK0) ◇ (sKf5 ◇ sKf9)) := superpose eq10029 eq8566 -- superposition 8566,10029
    have eq10047 : sKf6 = ((sKf5 ◇ sK0) ◇ (sKf5 ◇ sKf9)) := superpose eq9416 eq10046 -- forward demodulation 10046,9416
    have eq10064 : (sKf5 ◇ (sKf5 ◇ sK0)) = (sKf9 ◇ sKf6) := superpose eq10047 eq7987 -- superposition 7987,10047
    have eq10065 : sK0 = (sKf9 ◇ sKf6) := superpose eq7262 eq10064 -- forward demodulation 10064,7262
    have eq10107 : (sKf5 ◇ (sK4 ◇ sKf9)) = ((sKf5 ◇ (sK4 ◇ sKf10)) ◇ (sKf5 ◇ sK4)) := superpose eq8639 eq8566 -- superposition 8566,8639
    have eq10108 : sKf10 = (sKf5 ◇ (sK4 ◇ sKf9)) := superpose eq9409 eq10107 -- forward demodulation 10107,9409
    have eq10190 : (sKf5 ◇ (sK4 ◇ sKf6)) = ((sKf5 ◇ (sK4 ◇ sKf7)) ◇ (sKf5 ◇ sK4)) := superpose eq8745 eq8566 -- superposition 8566,8745
    have eq10191 : sKf7 = (sKf5 ◇ (sK4 ◇ sKf6)) := superpose eq9409 eq10190 -- forward demodulation 10190,9409
    have eq10192 : (sK4 ◇ sKf6) = (sKf5 ◇ sKf7) := superpose eq10191 eq7262 -- superposition 7262,10191
    have eq10203 : sKf10 = (sKf12 ◇ (sK4 ◇ sKf6)) := superpose eq10192 eq8636 -- backward demodulation 8636,10192
    have eq10492 : sKf9 = (sKf10 ◇ (sKf5 ◇ sK4)) := superpose eq10108 eq9409 -- superposition 9409,10108
    have eq10547 (X0 : G) : ((sKf5 ◇ (sKf7 ◇ X0)) ◇ (sK4 ◇ sKf6)) = X0 := superpose eq10192 eq9409 -- superposition 9409,10192
    have eq11846 (X0 : G) : (sKf5 ◇ X0) = (((sKf5 ◇ X0) ◇ sKf8) ◇ (sKf5 ◇ sKf8)) := superpose eq9456 eq9709 -- superposition 9709,9456
    have eq11918 (X0 : G) : (sKf5 ◇ X0) = (((sKf5 ◇ X0) ◇ sKf8) ◇ sKf6) := superpose eq9416 eq11846 -- forward demodulation 11846,9416
    have eq12676 (X0 : G) : sKf6 = (sKf5 ◇ ((sKf5 ◇ X0) ◇ ((sKf6 ◇ sK2) ◇ (X0 ◇ sK2)))) := superpose eq8566 eq8018 -- superposition 8018,8566
    have eq12889 (X0 : G) : ((X0 ◇ sKf8) ◇ sKf6) = X0 := superpose eq7262 eq11918 -- superposition 11918,7262
    have eq16368 (X0 X1 : G) : (sKf5 ◇ (X0 ◇ X1)) = ((sKf5 ◇ (X0 ◇ (X1 ◇ X0))) ◇ (sKf5 ◇ X0)) := superpose eq9700 eq8566 -- superposition 8566,9700
    have eq16372 (X0 X1 : G) : (X1 ◇ X0) = (sKf5 ◇ (X0 ◇ X1)) := superpose eq9409 eq16368 -- forward demodulation 16368,9409
    have eq16710 (X0 X1 : G) : ((X0 ◇ X1) ◇ (sKf5 ◇ X1)) = X0 := superpose eq16372 eq9409 -- backward demodulation 9409,16372
    have eq16774 (X0 : G) : sKf6 = (((sKf6 ◇ sK2) ◇ (X0 ◇ sK2)) ◇ (sKf5 ◇ X0)) := superpose eq16372 eq12676 -- backward demodulation 12676,16372
    have eq16805 (X0 : G) : ((X0 ◇ sKf7) ◇ (sK4 ◇ sKf6)) = X0 := superpose eq16372 eq10547 -- backward demodulation 10547,16372
    have eq17430 (X0 X1 X2 : G) : ((X2 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X2 := superpose eq16372 eq16710 -- superposition 16710,16372
    have eq17759 (X0 : G) : sKf6 = ((sKf5 ◇ X0) ◇ ((sKf8 ◇ sKf9) ◇ (X0 ◇ sKf9))) := superpose eq8566 eq10039 -- superposition 10039,8566
    have eq20463 (X0 : G) : (X0 ◇ sKf6) = (sKf5 ◇ ((sKf6 ◇ sK2) ◇ (X0 ◇ sK2))) := superpose eq16774 eq7987 -- superposition 7987,16774
    have eq20470 (X0 : G) : (X0 ◇ sKf6) = ((X0 ◇ sK2) ◇ (sKf6 ◇ sK2)) := superpose eq16372 eq20463 -- forward demodulation 20463,16372
    have eq20506 (X0 : G) : (X0 ◇ sK2) = ((X0 ◇ sKf6) ◇ (sK2 ◇ sKf6)) := superpose eq20470 eq17430 -- superposition 17430,20470
    have eq20559 : (sKf9 ◇ sK2) = (sK0 ◇ (sK2 ◇ sKf6)) := superpose eq10065 eq20506 -- superposition 20506,10065
    have eq20565 (X0 : G) : (sKf5 ◇ (X0 ◇ sK2)) = ((sK2 ◇ sKf6) ◇ (X0 ◇ sKf6)) := superpose eq20506 eq16372 -- superposition 16372,20506
    have eq20568 (X0 : G) : (sK2 ◇ X0) = ((sK2 ◇ sKf6) ◇ (X0 ◇ sKf6)) := superpose eq16372 eq20565 -- forward demodulation 20565,16372
    have eq20582 : ((sK2 ◇ sKf6) ◇ sK0) = (sKf5 ◇ (sKf9 ◇ sK2)) := superpose eq20559 eq16372 -- superposition 16372,20559
    have eq20585 : (sK2 ◇ sKf9) = ((sK2 ◇ sKf6) ◇ sK0) := superpose eq16372 eq20582 -- forward demodulation 20582,16372
    have eq20589 : (sKf5 ◇ (sK2 ◇ sKf6)) = ((sKf5 ◇ sK0) ◇ (sK2 ◇ sKf9)) := superpose eq20585 eq8566 -- superposition 8566,20585
    have eq20591 : (sK2 ◇ sKf6) = ((sK2 ◇ sKf9) ◇ (sKf5 ◇ sK0)) := superpose eq20585 eq16710 -- superposition 16710,20585
    have eq20593 : (sKf6 ◇ sK2) = ((sKf5 ◇ sK0) ◇ (sK2 ◇ sKf9)) := superpose eq16372 eq20589 -- forward demodulation 20589,16372
    have eq21950 (X0 : G) : ((sK2 ◇ sKf6) ◇ X0) = (sK2 ◇ (X0 ◇ sKf8)) := superpose eq12889 eq20568 -- superposition 20568,12889
    have eq22164 : (sKf5 ◇ (sK2 ◇ sKf6)) = (sKf11 ◇ (sK2 ◇ (sKf12 ◇ sKf8))) := superpose eq21950 eq8390 -- superposition 8390,21950
    have eq22165 : (sK2 ◇ sKf6) = ((sK2 ◇ (sKf12 ◇ sKf8)) ◇ sKf11) := superpose eq21950 eq9004 -- superposition 9004,21950
    have eq22174 : (sKf6 ◇ sK2) = (sKf11 ◇ (sK2 ◇ (sKf12 ◇ sKf8))) := superpose eq16372 eq22164 -- forward demodulation 22164,16372
    have eq22220 (X0 : G) : (sKf5 ◇ (sKf5 ◇ sK0)) = ((((sKf5 ◇ sK0) ◇ (sK2 ◇ sKf9)) ◇ X0) ◇ (((sKf5 ◇ sK0) ◇ (sK2 ◇ sKf6)) ◇ X0)) := superpose eq20591 eq7988 -- superposition 7988,20591
    have eq22227 (X0 : G) : (sKf5 ◇ (sKf5 ◇ sK0)) = (((sKf6 ◇ sK2) ◇ X0) ◇ (((sKf5 ◇ sK0) ◇ (sK2 ◇ sKf6)) ◇ X0)) := superpose eq20593 eq22220 -- forward demodulation 22220,20593
    have eq22232 (X0 : G) : (sK0 ◇ sKf5) = (((sKf6 ◇ sK2) ◇ X0) ◇ (((sKf5 ◇ sK0) ◇ (sK2 ◇ sKf6)) ◇ X0)) := superpose eq16372 eq22227 -- forward demodulation 22227,16372
    have eq22234 (X0 : G) : sK0 = (((sKf6 ◇ sK2) ◇ X0) ◇ (((sKf5 ◇ sK0) ◇ (sK2 ◇ sKf6)) ◇ X0)) := superpose eq6444 eq22232 -- forward demodulation 22232,6444
    have eq22306 (X0 : G) : (sKf5 ◇ sKf11) = (((sKf11 ◇ (sK2 ◇ (sKf12 ◇ sKf8))) ◇ X0) ◇ ((sKf11 ◇ (sK2 ◇ sKf6)) ◇ X0)) := superpose eq22165 eq7988 -- superposition 7988,22165
    have eq22313 (X0 : G) : (sKf5 ◇ sKf11) = (((sKf6 ◇ sK2) ◇ X0) ◇ ((sKf11 ◇ (sK2 ◇ sKf6)) ◇ X0)) := superpose eq22174 eq22306 -- forward demodulation 22306,22174
    have eq22320 (X0 : G) : sKf12 = (((sKf6 ◇ sK2) ◇ X0) ◇ ((sKf11 ◇ (sK2 ◇ sKf6)) ◇ X0)) := superpose eq23 eq22313 -- forward demodulation 22313,23
    have eq22922 : sKf6 = (sKf12 ◇ ((sKf8 ◇ sKf9) ◇ (sKf11 ◇ sKf9))) := superpose eq23 eq17759 -- superposition 17759,23
    have eq22957 (X0 : G) : (sKf5 ◇ sKf12) = ((sKf6 ◇ X0) ◇ ((sKf12 ◇ (((sKf8 ◇ sKf9) ◇ (sKf11 ◇ sKf9)) ◇ sKf12)) ◇ X0)) := superpose eq22922 eq7988 -- superposition 7988,22922
    have eq22959 : (sKf5 ◇ sKf6) = (((sKf8 ◇ sKf9) ◇ (sKf11 ◇ sKf9)) ◇ sKf12) := superpose eq22922 eq16372 -- superposition 16372,22922
    have eq22962 : sKf8 = (((sKf8 ◇ sKf9) ◇ (sKf11 ◇ sKf9)) ◇ sKf12) := superpose eq9415 eq22959 -- forward demodulation 22959,9415
    have eq22964 (X0 : G) : sKf11 = ((sKf6 ◇ X0) ◇ ((sKf12 ◇ (((sKf8 ◇ sKf9) ◇ (sKf11 ◇ sKf9)) ◇ sKf12)) ◇ X0)) := superpose eq7986 eq22957 -- forward demodulation 22957,7986
    have eq22969 (X0 : G) : sKf11 = ((sKf6 ◇ X0) ◇ ((sKf12 ◇ sKf8) ◇ X0)) := superpose eq22962 eq22964 -- forward demodulation 22964,22962
    have eq23029 : sKf11 = (sKf7 ◇ ((sKf12 ◇ sKf8) ◇ sK4)) := superpose eq13 eq22969 -- superposition 22969,13
    have eq23030 : sKf11 = ((sKf5 ◇ sK0) ◇ ((sKf12 ◇ sKf8) ◇ sKf9)) := superpose eq9418 eq22969 -- superposition 22969,9418
    have eq23090 : (sKf5 ◇ sKf11) = (((sKf12 ◇ sKf8) ◇ sK4) ◇ sKf7) := superpose eq23029 eq16372 -- superposition 16372,23029
    have eq23093 : sKf12 = (((sKf12 ◇ sKf8) ◇ sK4) ◇ sKf7) := superpose eq23 eq23090 -- forward demodulation 23090,23
    have eq23106 : (sKf12 ◇ (sK4 ◇ sKf6)) = ((sKf12 ◇ sKf8) ◇ sK4) := superpose eq23093 eq16805 -- superposition 16805,23093
    have eq23111 : sKf10 = ((sKf12 ◇ sKf8) ◇ sK4) := superpose eq10203 eq23106 -- forward demodulation 23106,10203
    have eq23126 : (sKf10 ◇ (sKf5 ◇ sK4)) = (sKf12 ◇ sKf8) := superpose eq23111 eq16710 -- superposition 16710,23111
    have eq23131 : sKf9 = (sKf12 ◇ sKf8) := superpose eq10492 eq23126 -- forward demodulation 23126,10492
    have eq23186 : sKf11 = ((sKf5 ◇ sK0) ◇ (sKf9 ◇ sKf9)) := superpose eq23131 eq23030 -- backward demodulation 23030,23131
    have eq23206 : sKf11 = ((sKf5 ◇ sK0) ◇ sKf5) := superpose eq2083 eq23186 -- forward demodulation 23186,2083
    have eq23258 : sKf11 = (sKf5 ◇ sK0) := superpose eq6444 eq23206 -- forward demodulation 23206,6444
    have eq23307 (X0 : G) : sK0 = (((sKf6 ◇ sK2) ◇ X0) ◇ ((sKf11 ◇ (sK2 ◇ sKf6)) ◇ X0)) := superpose eq23258 eq22234 -- backward demodulation 22234,23258
    have eq23314 : sK0 = sKf12 := superpose eq23307 eq22320 -- backward demodulation 22320,23307
    subsumption eq23314 eq24
  exact Equation73300470_implies_Equation42323216 G hTarget

end HNAllLaws

#print axioms HNAllLaws.Equation73287395_implies_Equation42323216
