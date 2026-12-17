import equational_theories.HNAllLaws.Middle
import equational_theories.Superposition
import Mathlib.Tactic.ByContra

namespace HNAllLaws

theorem Equation125133271_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation125133271 G) : Equation42323216 G := by
  let finv0 (y x : G) := Classical.choose (Middle.rightSurjective125133271 h y x)
  have h0r (y x : G) : finv0 y x ◇ y = x :=
    Classical.choose_spec (Middle.rightSurjective125133271 h y x)
  let finv1 (y x : G) := Middle.inverseOnImage (fun v => y ◇ v) x
  have h1l (y x : G) : finv1 y (y ◇ x) = x :=
    Middle.inverseOnImage_left _ (Middle.leftInjective125133271 h y) x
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
  have eq8 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 : G) : (finv1 X0 (X0 ◇ X1)) = X1 := mod_symm (h1l ..)
  have eq10 (X0 X1 : G) : ((finv0 X0 X1) ◇ X0) = X1 := mod_symm (h0r ..)
  have eq11 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X3) ◇ X2)) ◇ (X3 ◇ X2)) = X0 := mod_symm (h ..)
  have eq12 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 12
  have eq13 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 14
  have eq15 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 16
  have eq17 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 18
  have eq19 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 20
  have eq21 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 22
  have eq23 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq22 ..) -- reorient equations 22
  have eq24 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 24
  have eq25 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq24 ..) -- reorient equations 24
  have eq26 : sK0 ≠ sKf9 := mod_symm eq8 -- definition folding 8,25,23,21,19,13,17,15,13
  have eq34 (X0 X1 : G) : (finv1 (finv0 X1 X0) X0) = X1 := superpose eq10 eq9 -- superposition 9,10
  have eq35 (X0 X1 X2 : G) : (((sKf3 ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X2) ◇ X0)) ◇ (X2 ◇ X0)) = X1 := superpose eq13 eq11 -- superposition 11,13
  have eq36 (X0 X1 X2 X3 X4 X5 : G) : (X4 ◇ X3) = ((((X1 ◇ X1) ◇ X0) ◇ (((((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X3 ◇ X4) ◇ X3)) ◇ X5) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X3 ◇ X4) ◇ X3)))) ◇ (X5 ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X3 ◇ X4) ◇ X3)))) := superpose eq11 eq11 -- superposition 11,11
  have eq37 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (((finv0 X2 X0) ◇ X3) ◇ (finv0 X2 X0))) ◇ (X3 ◇ (finv0 X2 X0))) = X2 := superpose eq10 eq11 -- superposition 11,10
  have eq49 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (sKf3 ◇ X1)) ◇ (sKf4 ◇ sKf3)) ◇ (sK0 ◇ sKf3)) = X1 := superpose eq15 eq11 -- superposition 11,15
  have eq55 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X2 ◇ (finv0 X2 X0)) ◇ X2)) ◇ X0) = X3 := superpose eq10 eq11 -- superposition 11,10
  have eq56 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (sK1 ◇ X1)) ◇ (sKf3 ◇ sK1)) ◇ sKf3) = X1 := superpose eq13 eq11 -- superposition 11,13
  have eq63 (X0 X1 X2 X3 : G) : (X3 ◇ X2) = (finv1 (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X2 ◇ X3) ◇ X2)) X0) := superpose eq11 eq9 -- superposition 9,11
  have eq64 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (sK1 ◇ X1)) ◇ sKf6) ◇ sKf3) = X1 := superpose eq19 eq56 -- forward demodulation 56,19
  have eq66 (X0 : G) : (((sKf3 ◇ (sK1 ◇ X0)) ◇ sKf6) ◇ sKf3) = X0 := superpose eq13 eq64 -- superposition 64,13
  have eq73 : sK1 = (((sKf3 ◇ sKf3) ◇ sKf6) ◇ sKf3) := superpose eq13 eq66 -- superposition 66,13
  have eq109 (X0 X1 X2 : G) : (((sKf3 ◇ X0) ◇ (((finv0 X1 X0) ◇ X2) ◇ (finv0 X1 X0))) ◇ (X2 ◇ (finv0 X1 X0))) = X1 := superpose eq10 eq35 -- superposition 35,10
  have eq110 (X0 : G) : sK1 = (((sKf3 ◇ sKf3) ◇ ((sK1 ◇ X0) ◇ sK1)) ◇ (X0 ◇ sK1)) := superpose eq13 eq35 -- superposition 35,13
  have eq112 (X0 : G) : sK0 = (((sKf3 ◇ sKf4) ◇ ((sKf3 ◇ X0) ◇ sKf3)) ◇ (X0 ◇ sKf3)) := superpose eq15 eq35 -- superposition 35,15
  have eq113 (X0 : G) : sK1 = (((sKf3 ◇ sKf6) ◇ ((sKf3 ◇ X0) ◇ sKf3)) ◇ (X0 ◇ sKf3)) := superpose eq19 eq35 -- superposition 35,19
  have eq114 (X0 : G) : sK2 = (((sKf3 ◇ sKf5) ◇ ((sKf4 ◇ X0) ◇ sKf4)) ◇ (X0 ◇ sKf4)) := superpose eq17 eq35 -- superposition 35,17
  have eq116 (X0 : G) : sK2 = (((sKf3 ◇ sKf7) ◇ ((sKf6 ◇ X0) ◇ sKf6)) ◇ (X0 ◇ sKf6)) := superpose eq21 eq35 -- superposition 35,21
  have eq125 (X0 X1 X2 : G) : (((sKf3 ◇ ((finv0 X1 X0) ◇ X2)) ◇ (X0 ◇ (finv0 X1 X0))) ◇ (X1 ◇ (finv0 X1 X0))) = X2 := superpose eq10 eq35 -- superposition 35,10
  have eq128 (X0 : G) : (((sKf3 ◇ (sKf3 ◇ X0)) ◇ (sKf4 ◇ sKf3)) ◇ (sK0 ◇ sKf3)) = X0 := superpose eq15 eq35 -- superposition 35,15
  have eq131 (X0 : G) : (((sKf3 ◇ (sKf5 ◇ X0)) ◇ (sKf8 ◇ sKf5)) ◇ (sKf7 ◇ sKf5)) = X0 := superpose eq23 eq35 -- superposition 35,23
  have eq135 (X0 X1 : G) : (((sKf3 ◇ (sKf3 ◇ X1)) ◇ ((sKf3 ◇ ((sKf3 ◇ (sK1 ◇ X0)) ◇ sKf6)) ◇ sKf3)) ◇ X0) = X1 := superpose eq66 eq35 -- superposition 35,66
  have eq141 (X0 X1 X2 : G) : (((sKf3 ◇ (X1 ◇ X2)) ◇ ((X1 ◇ (finv0 X1 X0)) ◇ X1)) ◇ X0) = X2 := superpose eq10 eq35 -- superposition 35,10
  have eq145 (X0 : G) : (((sKf3 ◇ (sK1 ◇ X0)) ◇ ((sK1 ◇ sKf3) ◇ sK1)) ◇ sKf6) = X0 := superpose eq19 eq35 -- superposition 35,19
  have eq149 (X0 X1 X2 : G) : (X2 ◇ X1) = (finv1 ((sKf3 ◇ (X1 ◇ X0)) ◇ ((X1 ◇ X2) ◇ X1)) X0) := superpose eq35 eq9 -- superposition 9,35
  have eq164 : sK1 = (((sKf3 ◇ sKf3) ◇ ((sK1 ◇ sKf3) ◇ sK1)) ◇ sKf6) := superpose eq19 eq110 -- superposition 110,19
  have eq186 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (sKf6 ◇ X1)) ◇ ((sKf6 ◇ ((sKf3 ◇ sKf3) ◇ ((sK1 ◇ sKf3) ◇ sK1))) ◇ sKf6)) ◇ sK1) = X1 := superpose eq164 eq11 -- superposition 11,164
  have eq259 : sK1 = (((sKf3 ◇ sKf6) ◇ (sKf6 ◇ sKf3)) ◇ (sK1 ◇ sKf3)) := superpose eq19 eq113 -- superposition 113,19
  have eq293 (X0 : G) : (X0 ◇ sKf4) = (finv1 ((sKf3 ◇ sKf5) ◇ ((sKf4 ◇ X0) ◇ sKf4)) sK2) := superpose eq114 eq9 -- superposition 9,114
  have eq327 (X0 : G) : (X0 ◇ sKf6) = (finv1 ((sKf3 ◇ sKf7) ◇ ((sKf6 ◇ X0) ◇ sKf6)) sK2) := superpose eq116 eq9 -- superposition 9,116
  have eq393 (X0 : G) : (sKf7 ◇ sKf5) = (finv1 ((sKf3 ◇ (sKf5 ◇ X0)) ◇ (sKf8 ◇ sKf5)) X0) := superpose eq131 eq9 -- superposition 9,131
  have eq1736 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (((finv0 X2 X0) ◇ (finv0 (finv0 X2 X0) X3)) ◇ (finv0 X2 X0))) ◇ X3) = X2 := superpose eq10 eq55 -- superposition 55,10
  have eq2515 (X0 X1 : G) : ((sKf4 ◇ (((finv0 X0 sK0) ◇ X1) ◇ (finv0 X0 sK0))) ◇ (X1 ◇ (finv0 X0 sK0))) = X0 := superpose eq15 eq109 -- superposition 109,15
  have eq2516 (X0 X1 : G) : ((sKf6 ◇ (((finv0 X0 sK1) ◇ X1) ◇ (finv0 X0 sK1))) ◇ (X1 ◇ (finv0 X0 sK1))) = X0 := superpose eq19 eq109 -- superposition 109,19
  have eq2517 (X0 X1 : G) : (((sKf3 ◇ X0) ◇ (X0 ◇ (finv0 X1 X0))) ◇ (X1 ◇ (finv0 X1 X0))) = X1 := superpose eq10 eq109 -- superposition 109,10
  have eq2660 (X0 X1 : G) : ((sKf4 ◇ (((finv0 X1 sK0) ◇ (finv0 (finv0 X1 sK0) X0)) ◇ (finv0 X1 sK0))) ◇ X0) = X1 := superpose eq10 eq2515 -- superposition 2515,10
  have eq2693 (X0 X1 : G) : ((sKf6 ◇ (((finv0 X1 sK1) ◇ (finv0 (finv0 X1 sK1) X0)) ◇ (finv0 X1 sK1))) ◇ X0) = X1 := superpose eq10 eq2516 -- superposition 2516,10
  have eq2710 (X0 : G) : ((((finv0 X0 sK0) ◇ (finv0 (finv0 X0 sK0) sKf4)) ◇ (finv0 X0 sK0)) ◇ sKf4) = (finv1 ((sKf3 ◇ sKf5) ◇ X0) sK2) := superpose eq2660 eq293 -- superposition 293,2660
  have eq2712 (X0 X1 X2 : G) : ((((finv0 X0 sK0) ◇ (finv0 (finv0 X0 sK0) sKf4)) ◇ (finv0 X0 sK0)) ◇ sKf4) = (finv1 (((X1 ◇ X1) ◇ (sKf4 ◇ X2)) ◇ X0) X2) := superpose eq2660 eq63 -- superposition 63,2660
  have eq2713 (X0 X1 : G) : ((((finv0 X0 sK0) ◇ (finv0 (finv0 X0 sK0) sKf4)) ◇ (finv0 X0 sK0)) ◇ sKf4) = (finv1 ((sKf3 ◇ (sKf4 ◇ X1)) ◇ X0) X1) := superpose eq2660 eq149 -- superposition 149,2660
  have eq2714 (X0 X1 : G) : (((sKf3 ◇ (sKf4 ◇ X1)) ◇ X0) ◇ ((((finv0 X0 sK0) ◇ (finv0 (finv0 X0 sK0) sKf4)) ◇ (finv0 X0 sK0)) ◇ sKf4)) = X1 := superpose eq2660 eq35 -- superposition 35,2660
  have eq2715 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (sKf4 ◇ X2)) ◇ X0) ◇ ((((finv0 X0 sK0) ◇ (finv0 (finv0 X0 sK0) sKf4)) ◇ (finv0 X0 sK0)) ◇ sKf4)) = X2 := superpose eq2660 eq11 -- superposition 11,2660
  have eq2755 (X0 X1 X2 : G) : (finv1 ((sKf3 ◇ sKf5) ◇ X0) sK2) = (finv1 (((X1 ◇ X1) ◇ (sKf4 ◇ X2)) ◇ X0) X2) := superpose eq2710 eq2712 -- backward demodulation 2712,2710
  have eq2756 (X0 X1 : G) : (finv1 ((sKf3 ◇ sKf5) ◇ X0) sK2) = (finv1 ((sKf3 ◇ (sKf4 ◇ X1)) ◇ X0) X1) := superpose eq2710 eq2713 -- backward demodulation 2713,2710
  have eq2757 (X0 X1 : G) : (((sKf3 ◇ (sKf4 ◇ X1)) ◇ X0) ◇ (finv1 ((sKf3 ◇ sKf5) ◇ X0) sK2)) = X1 := superpose eq2710 eq2714 -- backward demodulation 2714,2710
  have eq2758 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (sKf4 ◇ X2)) ◇ X0) ◇ (finv1 ((sKf3 ◇ sKf5) ◇ X0) sK2)) = X2 := superpose eq2710 eq2715 -- backward demodulation 2715,2710
  have eq2862 (X0 : G) : ((((finv0 X0 sK1) ◇ (finv0 (finv0 X0 sK1) sKf6)) ◇ (finv0 X0 sK1)) ◇ sKf6) = (finv1 ((sKf3 ◇ sKf7) ◇ X0) sK2) := superpose eq2693 eq327 -- superposition 327,2693
  have eq2865 (X0 X1 : G) : ((((finv0 X0 sK1) ◇ (finv0 (finv0 X0 sK1) sKf6)) ◇ (finv0 X0 sK1)) ◇ sKf6) = (finv1 ((sKf3 ◇ (sKf6 ◇ X1)) ◇ X0) X1) := superpose eq2693 eq149 -- superposition 149,2693
  have eq2866 (X0 X1 : G) : (((sKf3 ◇ (sKf6 ◇ X1)) ◇ X0) ◇ ((((finv0 X0 sK1) ◇ (finv0 (finv0 X0 sK1) sKf6)) ◇ (finv0 X0 sK1)) ◇ sKf6)) = X1 := superpose eq2693 eq35 -- superposition 35,2693
  have eq2908 (X0 X1 : G) : (finv1 ((sKf3 ◇ sKf7) ◇ X0) sK2) = (finv1 ((sKf3 ◇ (sKf6 ◇ X1)) ◇ X0) X1) := superpose eq2862 eq2865 -- backward demodulation 2865,2862
  have eq2909 (X0 X1 : G) : (((sKf3 ◇ (sKf6 ◇ X1)) ◇ X0) ◇ (finv1 ((sKf3 ◇ sKf7) ◇ X0) sK2)) = X1 := superpose eq2862 eq2866 -- backward demodulation 2866,2862
  have eq2957 (X0 X1 X2 : G) : ((X0 ◇ (((finv0 X1 (finv1 ((sKf3 ◇ sKf7) ◇ (sKf3 ◇ (sKf6 ◇ X0))) sK2)) ◇ X2) ◇ (finv0 X1 (finv1 ((sKf3 ◇ sKf7) ◇ (sKf3 ◇ (sKf6 ◇ X0))) sK2)))) ◇ (X2 ◇ (finv0 X1 (finv1 ((sKf3 ◇ sKf7) ◇ (sKf3 ◇ (sKf6 ◇ X0))) sK2)))) = X1 := superpose eq2909 eq37 -- superposition 37,2909
  have eq3014 : (finv1 ((sKf3 ◇ sKf5) ◇ (sK0 ◇ sKf3)) sK2) = (finv1 sKf3 sKf3) := superpose eq49 eq2755 -- superposition 2755,49
  have eq3020 (X0 : G) : (((sKf3 ◇ (sKf4 ◇ X0)) ◇ (sK0 ◇ sKf3)) ◇ (finv1 sKf3 sKf3)) = X0 := superpose eq3014 eq2757 -- superposition 2757,3014
  have eq3085 : sKf3 = (sKf3 ◇ (finv1 ((sKf3 ◇ sKf5) ◇ (sK0 ◇ sKf3)) sK2)) := superpose eq49 eq2758 -- superposition 2758,49
  have eq3086 (X0 : G) : (sKf4 ◇ (finv1 ((sKf3 ◇ sKf5) ◇ (finv1 ((sKf3 ◇ sKf5) ◇ (sKf4 ◇ X0)) sK2)) sK2)) = X0 := superpose eq2758 eq2758 -- superposition 2758,2758
  have eq3089 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (sKf4 ◇ X1)) ◇ (sK0 ◇ sKf3)) ◇ (finv1 sKf3 sKf3)) = X1 := superpose eq3014 eq2758 -- superposition 2758,3014
  have eq3091 (X0 : G) : (finv1 ((sKf3 ◇ sKf5) ◇ (finv1 ((sKf3 ◇ sKf5) ◇ (sKf4 ◇ X0)) sK2)) sK2) = (finv1 sKf4 X0) := superpose eq2758 eq2755 -- superposition 2755,2758
  have eq3120 (X0 : G) : (sKf4 ◇ (finv1 sKf4 X0)) = X0 := superpose eq3091 eq3086 -- forward demodulation 3086,3091
  have eq3121 : sKf3 = (sKf3 ◇ (finv1 sKf3 sKf3)) := superpose eq3014 eq3085 -- forward demodulation 3085,3014
  have eq3125 (X0 : G) : sK2 = (((sKf3 ◇ sKf5) ◇ (X0 ◇ sKf4)) ◇ ((finv1 sKf4 X0) ◇ sKf4)) := superpose eq3120 eq114 -- superposition 114,3120
  have eq3127 (X0 : G) : ((finv1 sKf4 X0) ◇ sKf4) = (finv1 ((sKf3 ◇ sKf5) ◇ (X0 ◇ sKf4)) sK2) := superpose eq3120 eq293 -- superposition 293,3120
  have eq3132 (X0 : G) : (finv1 sKf4 X0) = (((sKf3 ◇ X0) ◇ (sK0 ◇ sKf3)) ◇ (finv1 sKf3 sKf3)) := superpose eq3120 eq3020 -- superposition 3020,3120
  have eq3173 : sK1 = (((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ ((finv1 sKf3 sKf3) ◇ sKf3)) := superpose eq3121 eq113 -- superposition 113,3121
  have eq3174 : (finv1 sKf3 sKf3) = (((sKf3 ◇ sKf3) ◇ (sKf4 ◇ sKf3)) ◇ (sK0 ◇ sKf3)) := superpose eq3121 eq128 -- superposition 128,3121
  have eq3186 (X0 : G) : ((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ (finv0 X0 (finv1 sKf3 sKf3)))) ◇ (X0 ◇ (finv0 X0 (finv1 sKf3 sKf3)))) = X0 := superpose eq3121 eq2517 -- superposition 2517,3121
  have eq3327 (X0 : G) : (finv1 ((sKf3 ◇ sKf5) ◇ X0) sK2) = ((finv1 sKf4 (finv0 sKf4 X0)) ◇ sKf4) := superpose eq10 eq3127 -- superposition 3127,10
  have eq3330 (X0 X1 : G) : (finv1 ((sKf3 ◇ (sKf4 ◇ X1)) ◇ X0) X1) = ((finv1 sKf4 (finv0 sKf4 X0)) ◇ sKf4) := superpose eq3327 eq2756 -- backward demodulation 2756,3327
  have eq3384 (X0 : G) : (finv1 sKf4 X0) = (finv1 ((sKf3 ◇ sKf5) ◇ ((finv1 sKf4 (finv0 sKf4 (sKf4 ◇ X0))) ◇ sKf4)) sK2) := superpose eq3327 eq3091 -- backward demodulation 3091,3327
  have eq3393 : (finv1 sKf3 sKf3) = ((finv1 sKf4 (finv0 sKf4 (sK0 ◇ sKf3))) ◇ sKf4) := superpose eq3327 eq3014 -- backward demodulation 3014,3327
  have eq3394 (X0 : G) : ((finv1 sKf4 X0) ◇ sKf4) = ((finv1 sKf4 (finv0 sKf4 (X0 ◇ sKf4))) ◇ sKf4) := superpose eq3327 eq3127 -- backward demodulation 3127,3327
  have eq3424 (X0 : G) : (finv1 sKf4 X0) = ((finv1 sKf4 (finv0 sKf4 ((finv1 sKf4 (finv0 sKf4 (sKf4 ◇ X0))) ◇ sKf4))) ◇ sKf4) := superpose eq3327 eq3384 -- forward demodulation 3384,3327
  have eq3447 (X0 : G) : (finv1 sKf4 X0) = ((finv1 sKf4 (finv1 sKf4 (finv0 sKf4 (sKf4 ◇ X0)))) ◇ sKf4) := superpose eq3394 eq3424 -- forward demodulation 3424,3394
  have eq3518 (X0 : G) : (finv1 sKf4 (finv1 sKf4 X0)) = ((finv1 sKf4 (finv1 sKf4 (finv0 sKf4 X0))) ◇ sKf4) := superpose eq3120 eq3447 -- superposition 3447,3120
  have eq3570 (X0 : G) : ((finv1 sKf3 sKf3) ◇ sKf3) = (((sKf3 ◇ sK1) ◇ ((((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ (finv0 ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) X0)) ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)))) ◇ X0) := superpose eq3173 eq141 -- superposition 141,3173
  have eq3572 (X0 : G) : (X0 ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3))) = (finv1 ((sKf3 ◇ sK1) ◇ ((((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ X0) ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)))) ((finv1 sKf3 sKf3) ◇ sKf3)) := superpose eq3173 eq149 -- superposition 149,3173
  have eq3573 (X0 : G) : (X0 ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3))) = (finv1 (sKf6 ◇ ((((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ X0) ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)))) ((finv1 sKf3 sKf3) ◇ sKf3)) := superpose eq19 eq3572 -- forward demodulation 3572,19
  have eq3574 (X0 : G) : ((finv1 sKf3 sKf3) ◇ sKf3) = ((sKf6 ◇ ((((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ (finv0 ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) X0)) ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)))) ◇ X0) := superpose eq19 eq3570 -- forward demodulation 3570,19
  have eq3629 (X0 : G) : ((finv1 sKf4 (finv1 sKf4 (finv0 sKf4 (X0 ◇ sKf4)))) ◇ sKf4) = ((finv1 sKf4 (finv0 sKf4 ((finv1 sKf4 X0) ◇ sKf4))) ◇ sKf4) := superpose eq3394 eq3394 -- superposition 3394,3394
  have eq3653 (X0 : G) : ((finv1 sKf4 (finv1 sKf4 (finv0 sKf4 (X0 ◇ sKf4)))) ◇ sKf4) = ((finv1 sKf4 (finv1 sKf4 X0)) ◇ sKf4) := superpose eq3394 eq3629 -- forward demodulation 3629,3394
  have eq3658 (X0 : G) : (finv1 sKf4 (finv1 sKf4 (X0 ◇ sKf4))) = ((finv1 sKf4 (finv1 sKf4 X0)) ◇ sKf4) := superpose eq3518 eq3653 -- forward demodulation 3653,3518
  have eq3696 : (finv1 sKf4 (finv1 sKf3 sKf3)) = ((sKf3 ◇ (sK0 ◇ sKf3)) ◇ (finv1 sKf3 sKf3)) := superpose eq3121 eq3132 -- superposition 3132,3121
  have eq4493 (X0 : G) : (finv1 sKf4 (X0 ◇ sKf4)) = (sKf4 ◇ ((finv1 sKf4 (finv1 sKf4 X0)) ◇ sKf4)) := superpose eq3658 eq3120 -- superposition 3120,3658
  have eq4594 (X0 : G) : (finv1 sKf4 ((sKf4 ◇ X0) ◇ sKf4)) = (sKf4 ◇ ((finv1 sKf4 X0) ◇ sKf4)) := superpose eq9 eq4493 -- superposition 4493,9
  have eq4706 (X0 : G) : ((sKf4 ◇ X0) ◇ sKf4) = (sKf4 ◇ (sKf4 ◇ ((finv1 sKf4 X0) ◇ sKf4))) := superpose eq4594 eq3120 -- superposition 3120,4594
  have eq4716 (X0 : G) : (sKf4 ◇ (sKf4 ◇ ((finv1 sKf4 X0) ◇ sKf4))) = ((sKf4 ◇ (finv0 sKf4 (X0 ◇ sKf4))) ◇ sKf4) := superpose eq3394 eq4706 -- superposition 4706,3394
  have eq4753 (X0 : G) : ((sKf4 ◇ X0) ◇ sKf4) = ((sKf4 ◇ (finv0 sKf4 (X0 ◇ sKf4))) ◇ sKf4) := superpose eq4706 eq4716 -- forward demodulation 4716,4706
  have eq4887 : ((sKf4 ◇ (finv1 sKf4 (finv0 sKf4 (sK0 ◇ sKf3)))) ◇ sKf4) = ((sKf4 ◇ (finv0 sKf4 (finv1 sKf3 sKf3))) ◇ sKf4) := superpose eq3393 eq4753 -- superposition 4753,3393
  have eq4942 : ((finv0 sKf4 (sK0 ◇ sKf3)) ◇ sKf4) = ((sKf4 ◇ (finv0 sKf4 (finv1 sKf3 sKf3))) ◇ sKf4) := superpose eq3120 eq4887 -- forward demodulation 4887,3120
  have eq5019 : (sK0 ◇ sKf3) = ((sKf4 ◇ (finv0 sKf4 (finv1 sKf3 sKf3))) ◇ sKf4) := superpose eq10 eq4942 -- forward demodulation 4942,10
  have eq5958 : sKf3 = ((finv1 sKf3 sKf3) ◇ (finv1 sKf3 sKf3)) := superpose eq3174 eq3089 -- superposition 3089,3174
  have eq6072 (X0 X1 : G) : ((((X0 ◇ X0) ◇ ((finv1 sKf3 sKf3) ◇ X1)) ◇ (sKf3 ◇ (finv1 sKf3 sKf3))) ◇ sKf3) = X1 := superpose eq5958 eq11 -- superposition 11,5958
  have eq6075 (X0 : G) : (((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ X0)) ◇ (sKf3 ◇ (finv1 sKf3 sKf3))) ◇ sKf3) = X0 := superpose eq5958 eq35 -- superposition 35,5958
  have eq6092 (X0 : G) : (((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ X0)) ◇ sKf3) ◇ sKf3) = X0 := superpose eq3121 eq6075 -- forward demodulation 6075,3121
  have eq6094 (X0 X1 : G) : ((((X0 ◇ X0) ◇ ((finv1 sKf3 sKf3) ◇ X1)) ◇ sKf3) ◇ sKf3) = X1 := superpose eq3121 eq6072 -- forward demodulation 6072,3121
  have eq6097 : (finv1 sKf3 sKf3) = (((sKf3 ◇ sKf3) ◇ sKf3) ◇ sKf3) := superpose eq5958 eq6092 -- superposition 6092,5958
  have eq6111 (X0 X1 X2 X3 X4 : G) : (sKf3 ◇ ((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ X0)) ◇ sKf3)) = ((((X1 ◇ X1) ◇ X2) ◇ (((((X3 ◇ X3) ◇ (((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ X0)) ◇ sKf3))) ◇ X4) ◇ (((X3 ◇ X3) ◇ (((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ X0)) ◇ sKf3))))) ◇ (X4 ◇ (((X3 ◇ X3) ◇ (((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ X0)) ◇ sKf3))))) := superpose eq6092 eq36 -- superposition 36,6092
  have eq6119 (X0 X1 : G) : (sKf3 ◇ ((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ X0)) ◇ sKf3)) = (finv1 ((sKf3 ◇ (((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ X0)) ◇ sKf3) ◇ X1)) ◇ (X0 ◇ ((sKf3 ◇ ((finv1 sKf3 sKf3) ◇ X0)) ◇ sKf3))) X1) := superpose eq6092 eq149 -- superposition 149,6092
  have eq6124 : sK1 = (((sKf3 ◇ sKf6) ◇ ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ sKf3)) ◇ sKf3)) ◇ (finv1 sKf3 sKf3)) := superpose eq6097 eq113 -- superposition 113,6097
  have eq6125 : sK0 = (((sKf3 ◇ sKf4) ◇ ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ sKf3)) ◇ sKf3)) ◇ (finv1 sKf3 sKf3)) := superpose eq6097 eq112 -- superposition 112,6097
  have eq6130 (X0 : G) : (((sKf3 ◇ (sKf3 ◇ X0)) ◇ ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ sKf3)) ◇ sKf3)) ◇ (finv1 sKf3 sKf3)) = X0 := superpose eq6097 eq35 -- superposition 35,6097
  have eq6131 (X0 : G) : sKf3 = (((sKf3 ◇ (finv1 sKf3 sKf3)) ◇ ((((sKf3 ◇ sKf3) ◇ sKf3) ◇ X0) ◇ ((sKf3 ◇ sKf3) ◇ sKf3))) ◇ (X0 ◇ ((sKf3 ◇ sKf3) ◇ sKf3))) := superpose eq6097 eq35 -- superposition 35,6097
  have eq6143 (X0 : G) : (X0 ◇ ((sKf3 ◇ sKf3) ◇ sKf3)) = (finv1 ((sKf3 ◇ (finv1 sKf3 sKf3)) ◇ ((((sKf3 ◇ sKf3) ◇ sKf3) ◇ X0) ◇ ((sKf3 ◇ sKf3) ◇ sKf3))) sKf3) := superpose eq6097 eq149 -- superposition 149,6097
  have eq6144 (X0 : G) : (X0 ◇ ((sKf3 ◇ sKf3) ◇ sKf3)) = (finv1 (sKf3 ◇ ((((sKf3 ◇ sKf3) ◇ sKf3) ◇ X0) ◇ ((sKf3 ◇ sKf3) ◇ sKf3))) sKf3) := superpose eq3121 eq6143 -- forward demodulation 6143,3121
  have eq6146 (X0 : G) : sKf3 = ((sKf3 ◇ ((((sKf3 ◇ sKf3) ◇ sKf3) ◇ X0) ◇ ((sKf3 ◇ sKf3) ◇ sKf3))) ◇ (X0 ◇ ((sKf3 ◇ sKf3) ◇ sKf3))) := superpose eq3121 eq6131 -- forward demodulation 6131,3121
  have eq6155 (X0 : G) : (finv1 sKf3 sKf3) = ((((X0 ◇ X0) ◇ sKf3) ◇ sKf3) ◇ sKf3) := superpose eq5958 eq6094 -- superposition 6094,5958
  have eq6183 : (finv1 sKf3 sKf3) = ((finv1 sKf3 sKf3) ◇ sKf3) := superpose eq6097 eq6155 -- superposition 6155,6097
  have eq6245 (X0 : G) : (X0 ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3))) = (finv1 (sKf6 ◇ ((((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ X0) ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)))) (finv1 sKf3 sKf3)) := superpose eq6183 eq3573 -- backward demodulation 3573,6183
  have eq6246 (X0 : G) : (finv1 sKf3 sKf3) = ((sKf6 ◇ ((((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ (finv0 ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) X0)) ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)))) ◇ X0) := superpose eq6183 eq3574 -- backward demodulation 3574,6183
  have eq6268 : sKf3 = (((sKf3 ◇ (finv1 sKf3 sKf3)) ◇ sKf3) ◇ sKf3) := superpose eq6183 eq6092 -- superposition 6092,6183
  have eq6309 : sKf3 = ((sKf3 ◇ sKf3) ◇ sKf3) := superpose eq3121 eq6268 -- forward demodulation 6268,3121
  have eq6317 : (sKf3 ◇ sKf3) = (finv1 sKf3 sKf3) := superpose eq6309 eq6097 -- backward demodulation 6097,6309
  have eq6321 : sK1 = (((sKf3 ◇ sKf6) ◇ ((sKf3 ◇ sKf3) ◇ sKf3)) ◇ (finv1 sKf3 sKf3)) := superpose eq6309 eq6124 -- backward demodulation 6124,6309
  have eq6322 : sK0 = (((sKf3 ◇ sKf4) ◇ ((sKf3 ◇ sKf3) ◇ sKf3)) ◇ (finv1 sKf3 sKf3)) := superpose eq6309 eq6125 -- backward demodulation 6125,6309
  have eq6326 (X0 : G) : (((sKf3 ◇ (sKf3 ◇ X0)) ◇ ((sKf3 ◇ sKf3) ◇ sKf3)) ◇ (finv1 sKf3 sKf3)) = X0 := superpose eq6309 eq6130 -- backward demodulation 6130,6309
  have eq6337 (X0 : G) : (X0 ◇ sKf3) = (finv1 (sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) sKf3) := superpose eq6309 eq6144 -- backward demodulation 6144,6309
  have eq6339 (X0 : G) : sKf3 = ((sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) ◇ (X0 ◇ sKf3)) := superpose eq6309 eq6146 -- backward demodulation 6146,6309
  have eq6346 (X0 : G) : (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ (finv1 sKf3 sKf3)) = X0 := superpose eq6309 eq6326 -- forward demodulation 6326,6309
  have eq6349 : sK0 = (((sKf3 ◇ sKf4) ◇ sKf3) ◇ (finv1 sKf3 sKf3)) := superpose eq6309 eq6322 -- forward demodulation 6322,6309
  have eq6350 : sK1 = (((sKf3 ◇ sKf6) ◇ sKf3) ◇ (finv1 sKf3 sKf3)) := superpose eq6309 eq6321 -- forward demodulation 6321,6309
  have eq6384 (X0 : G) : ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ (finv0 X0 (sKf3 ◇ sKf3)))) ◇ (X0 ◇ (finv0 X0 (sKf3 ◇ sKf3)))) = X0 := superpose eq6317 eq3186 -- backward demodulation 3186,6317
  have eq6424 : (finv1 sKf4 (sKf3 ◇ sKf3)) = ((sKf3 ◇ (sK0 ◇ sKf3)) ◇ (sKf3 ◇ sKf3)) := superpose eq6317 eq3696 -- backward demodulation 3696,6317
  have eq6528 : (sK0 ◇ sKf3) = ((sKf4 ◇ (finv0 sKf4 (sKf3 ◇ sKf3))) ◇ sKf4) := superpose eq6317 eq5019 -- backward demodulation 5019,6317
  have eq6611 (X0 X1 X2 X3 X4 : G) : (sKf3 ◇ ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0)) ◇ sKf3)) = ((((X1 ◇ X1) ◇ X2) ◇ (((((X3 ◇ X3) ◇ (((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0)) ◇ sKf3))) ◇ X4) ◇ (((X3 ◇ X3) ◇ (((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0)) ◇ sKf3))))) ◇ (X4 ◇ (((X3 ◇ X3) ◇ (((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0)) ◇ sKf3))))) := superpose eq6317 eq6111 -- backward demodulation 6111,6317
  have eq6619 (X0 X1 : G) : (sKf3 ◇ ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0)) ◇ sKf3)) = (finv1 ((sKf3 ◇ (((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0)) ◇ sKf3) ◇ X1)) ◇ (X0 ◇ ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0)) ◇ sKf3))) X1) := superpose eq6317 eq6119 -- backward demodulation 6119,6317
  have eq6644 : (sKf3 ◇ sKf3) = ((sKf3 ◇ sKf3) ◇ sKf3) := superpose eq6317 eq6183 -- backward demodulation 6183,6317
  have eq6697 (X0 : G) : (X0 ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3))) = (finv1 (sKf6 ◇ ((((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ X0) ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)))) (sKf3 ◇ sKf3)) := superpose eq6317 eq6245 -- backward demodulation 6245,6317
  have eq6698 (X0 : G) : (sKf3 ◇ sKf3) = ((sKf6 ◇ ((((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) ◇ (finv0 ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)) X0)) ◇ ((sKf3 ◇ sKf6) ◇ (sKf3 ◇ sKf3)))) ◇ X0) := superpose eq6317 eq6246 -- backward demodulation 6246,6317
  have eq6737 (X0 : G) : (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ (sKf3 ◇ sKf3)) = X0 := superpose eq6317 eq6346 -- forward demodulation 6346,6317
  have eq6740 : sK0 = (((sKf3 ◇ sKf4) ◇ sKf3) ◇ (sKf3 ◇ sKf3)) := superpose eq6317 eq6349 -- forward demodulation 6349,6317
  have eq6741 : sK1 = (((sKf3 ◇ sKf6) ◇ sKf3) ◇ (sKf3 ◇ sKf3)) := superpose eq6317 eq6350 -- forward demodulation 6350,6317
  have eq6744 : sKf3 = (sKf3 ◇ sKf3) := superpose eq6309 eq6644 -- forward demodulation 6644,6309
  have eq6747 : sK1 = ((sKf3 ◇ sKf6) ◇ sKf3) := superpose eq6744 eq73 -- backward demodulation 73,6744
  have eq6752 (X0 : G) : sK1 = ((sKf3 ◇ ((sK1 ◇ X0) ◇ sK1)) ◇ (X0 ◇ sK1)) := superpose eq6744 eq110 -- backward demodulation 110,6744
  have eq6758 : sK1 = ((sKf3 ◇ ((sK1 ◇ sKf3) ◇ sK1)) ◇ sKf6) := superpose eq6744 eq164 -- backward demodulation 164,6744
  have eq6774 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (sKf6 ◇ X1)) ◇ ((sKf6 ◇ (sKf3 ◇ ((sK1 ◇ sKf3) ◇ sK1))) ◇ sKf6)) ◇ sK1) = X1 := superpose eq6744 eq186 -- backward demodulation 186,6744
  have eq6992 (X0 : G) : ((sKf3 ◇ (sKf3 ◇ (finv0 X0 sKf3))) ◇ (X0 ◇ (finv0 X0 sKf3))) = X0 := superpose eq6744 eq6384 -- backward demodulation 6384,6744
  have eq7032 : (finv1 sKf4 sKf3) = ((sKf3 ◇ (sK0 ◇ sKf3)) ◇ sKf3) := superpose eq6744 eq6424 -- backward demodulation 6424,6744
  have eq7136 : (sK0 ◇ sKf3) = ((sKf4 ◇ (finv0 sKf4 sKf3)) ◇ sKf4) := superpose eq6744 eq6528 -- backward demodulation 6528,6744
  have eq7218 (X0 X1 X2 X3 X4 : G) : (sKf3 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3)) = ((((X1 ◇ X1) ◇ X2) ◇ (((((X3 ◇ X3) ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))) ◇ X4) ◇ (((X3 ◇ X3) ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))))) ◇ (X4 ◇ (((X3 ◇ X3) ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))))) := superpose eq6744 eq6611 -- backward demodulation 6611,6744
  have eq7226 (X0 X1 : G) : (sKf3 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3)) = (finv1 ((sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X1)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))) X1) := superpose eq6744 eq6619 -- backward demodulation 6619,6744
  have eq7303 (X0 : G) : (X0 ◇ ((sKf3 ◇ sKf6) ◇ sKf3)) = (finv1 (sKf6 ◇ ((((sKf3 ◇ sKf6) ◇ sKf3) ◇ X0) ◇ ((sKf3 ◇ sKf6) ◇ sKf3))) sKf3) := superpose eq6744 eq6697 -- backward demodulation 6697,6744
  have eq7304 (X0 : G) : sKf3 = ((sKf6 ◇ ((((sKf3 ◇ sKf6) ◇ sKf3) ◇ (finv0 ((sKf3 ◇ sKf6) ◇ sKf3) X0)) ◇ ((sKf3 ◇ sKf6) ◇ sKf3))) ◇ X0) := superpose eq6744 eq6698 -- backward demodulation 6698,6744
  have eq7331 (X0 : G) : (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ sKf3) = X0 := superpose eq6744 eq6737 -- backward demodulation 6737,6744
  have eq7333 : sK0 = (((sKf3 ◇ sKf4) ◇ sKf3) ◇ sKf3) := superpose eq6744 eq6740 -- backward demodulation 6740,6744
  have eq7334 : sK1 = (((sKf3 ◇ sKf6) ◇ sKf3) ◇ sKf3) := superpose eq6744 eq6741 -- backward demodulation 6741,6744
  have eq7360 (X0 : G) : (X0 ◇ sK1) = (finv1 (sKf6 ◇ ((sK1 ◇ X0) ◇ sK1)) sKf3) := superpose eq6747 eq7303 -- backward demodulation 7303,6747
  have eq7361 (X0 : G) : sKf3 = ((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X0)) ◇ sK1)) ◇ X0) := superpose eq6747 eq7304 -- backward demodulation 7304,6747
  have eq7369 : sK1 = (sK1 ◇ sKf3) := superpose eq6747 eq7334 -- backward demodulation 7334,6747
  have eq7375 (X0 : G) : (((sKf3 ◇ (sK1 ◇ X0)) ◇ (sK1 ◇ sK1)) ◇ sKf6) = X0 := superpose eq7369 eq145 -- backward demodulation 145,7369
  have eq7389 : sK1 = (((sKf3 ◇ sKf6) ◇ (sKf6 ◇ sKf3)) ◇ sK1) := superpose eq7369 eq259 -- backward demodulation 259,7369
  have eq7566 : sK1 = ((sKf3 ◇ (sK1 ◇ sK1)) ◇ sKf6) := superpose eq7369 eq6758 -- backward demodulation 6758,7369
  have eq7568 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (sKf6 ◇ X1)) ◇ ((sKf6 ◇ (sKf3 ◇ (sK1 ◇ sK1))) ◇ sKf6)) ◇ sK1) = X1 := superpose eq7369 eq6774 -- backward demodulation 6774,7369
  have eq7620 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (sKf6 ◇ X1)) ◇ ((sKf6 ◇ (sKf3 ◇ sKf3)) ◇ sKf6)) ◇ sK1) = X1 := superpose eq13 eq7568 -- forward demodulation 7568,13
  have eq7622 : sK1 = ((sKf3 ◇ sKf3) ◇ sKf6) := superpose eq13 eq7566 -- forward demodulation 7566,13
  have eq7695 (X0 : G) : (((sKf3 ◇ (sK1 ◇ X0)) ◇ sKf3) ◇ sKf6) = X0 := superpose eq13 eq7375 -- forward demodulation 7375,13
  have eq7713 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (sKf6 ◇ X1)) ◇ ((sKf6 ◇ sKf3) ◇ sKf6)) ◇ sK1) = X1 := superpose eq6744 eq7620 -- forward demodulation 7620,6744
  have eq7715 : sK1 = (sKf3 ◇ sKf6) := superpose eq6744 eq7622 -- forward demodulation 7622,6744
  have eq7719 (X0 : G) : sK1 = ((sK1 ◇ ((sKf3 ◇ X0) ◇ sKf3)) ◇ (X0 ◇ sKf3)) := superpose eq7715 eq113 -- backward demodulation 113,7715
  have eq7977 : sK1 = ((sK1 ◇ (sKf6 ◇ sKf3)) ◇ sK1) := superpose eq7715 eq7389 -- backward demodulation 7389,7715
  have eq8125 (X0 : G) : sKf6 = (((sKf3 ◇ sK1) ◇ ((sKf3 ◇ X0) ◇ sKf3)) ◇ (X0 ◇ sKf3)) := superpose eq7715 eq35 -- superposition 35,7715
  have eq8132 (X0 X1 : G) : sKf6 = ((((X0 ◇ X0) ◇ sK1) ◇ ((sKf3 ◇ (finv0 sKf3 X1)) ◇ sKf3)) ◇ X1) := superpose eq7715 eq55 -- superposition 55,7715
  have eq8145 (X0 : G) : sKf6 = ((sKf6 ◇ ((sKf3 ◇ X0) ◇ sKf3)) ◇ (X0 ◇ sKf3)) := superpose eq19 eq8125 -- forward demodulation 8125,19
  have eq8653 : sKf3 = (((sKf3 ◇ sK1) ◇ sKf3) ◇ sKf6) := superpose eq7369 eq7695 -- superposition 7695,7369
  have eq8675 : sKf3 = ((sKf6 ◇ sKf3) ◇ sKf6) := superpose eq19 eq8653 -- forward demodulation 8653,19
  have eq8678 (X0 X1 : G) : ((((X0 ◇ X0) ◇ (sKf6 ◇ X1)) ◇ sKf3) ◇ sK1) = X1 := superpose eq8675 eq7713 -- backward demodulation 7713,8675
  have eq8701 (X0 : G) : sKf6 = (((sKf3 ◇ sKf3) ◇ (((sKf6 ◇ sKf3) ◇ X0) ◇ (sKf6 ◇ sKf3))) ◇ (X0 ◇ (sKf6 ◇ sKf3))) := superpose eq8675 eq35 -- superposition 35,8675
  have eq8716 (X0 : G) : sKf6 = ((sKf3 ◇ (((sKf6 ◇ sKf3) ◇ X0) ◇ (sKf6 ◇ sKf3))) ◇ (X0 ◇ (sKf6 ◇ sKf3))) := superpose eq6744 eq8701 -- forward demodulation 8701,6744
  have eq10102 : sK1 = ((sKf3 ◇ sK1) ◇ ((sKf6 ◇ sKf3) ◇ sK1)) := superpose eq7977 eq6752 -- superposition 6752,7977
  have eq10158 : sK1 = (sKf6 ◇ ((sKf6 ◇ sKf3) ◇ sK1)) := superpose eq19 eq10102 -- forward demodulation 10102,19
  have eq10175 (X0 : G) : (finv1 ((sKf3 ◇ sKf7) ◇ X0) sK2) = (finv1 ((sKf3 ◇ sK1) ◇ X0) ((sKf6 ◇ sKf3) ◇ sK1)) := superpose eq10158 eq2908 -- superposition 2908,10158
  have eq10179 : ((sKf6 ◇ sKf3) ◇ sK1) = (finv1 sKf6 sK1) := superpose eq10158 eq9 -- superposition 9,10158
  have eq10238 (X0 : G) : (finv1 ((sKf3 ◇ sKf7) ◇ X0) sK2) = (finv1 ((sKf3 ◇ sK1) ◇ X0) (finv1 sKf6 sK1)) := superpose eq10179 eq10175 -- forward demodulation 10175,10179
  have eq10252 (X0 : G) : (finv1 ((sKf3 ◇ sKf7) ◇ X0) sK2) = (finv1 (sKf6 ◇ X0) (finv1 sKf6 sK1)) := superpose eq19 eq10238 -- forward demodulation 10238,19
  have eq10254 (X0 : G) : ((((finv0 X0 sK1) ◇ (finv0 (finv0 X0 sK1) sKf6)) ◇ (finv0 X0 sK1)) ◇ sKf6) = (finv1 (sKf6 ◇ X0) (finv1 sKf6 sK1)) := superpose eq10252 eq2862 -- backward demodulation 2862,10252
  have eq10257 (X0 X1 : G) : (finv1 ((sKf3 ◇ (sKf6 ◇ X1)) ◇ X0) X1) = (finv1 (sKf6 ◇ X0) (finv1 sKf6 sK1)) := superpose eq10252 eq2908 -- backward demodulation 2908,10252
  have eq10258 (X0 X1 : G) : (((sKf3 ◇ (sKf6 ◇ X1)) ◇ X0) ◇ (finv1 (sKf6 ◇ X0) (finv1 sKf6 sK1))) = X1 := superpose eq10252 eq2909 -- backward demodulation 2909,10252
  have eq10332 (X0 X1 X2 : G) : ((X0 ◇ (((finv0 X1 (finv1 (sKf6 ◇ (sKf3 ◇ (sKf6 ◇ X0))) (finv1 sKf6 sK1))) ◇ X2) ◇ (finv0 X1 (finv1 (sKf6 ◇ (sKf3 ◇ (sKf6 ◇ X0))) (finv1 sKf6 sK1))))) ◇ (X2 ◇ (finv0 X1 (finv1 (sKf6 ◇ (sKf3 ◇ (sKf6 ◇ X0))) (finv1 sKf6 sK1))))) = X1 := superpose eq10252 eq2957 -- backward demodulation 2957,10252
  have eq10597 : sK1 = ((sK1 ◇ (sK1 ◇ sKf3)) ◇ (sKf6 ◇ sKf3)) := superpose eq7715 eq7719 -- superposition 7719,7715
  have eq10666 : sK1 = ((sK1 ◇ sK1) ◇ (sKf6 ◇ sKf3)) := superpose eq7369 eq10597 -- forward demodulation 10597,7369
  have eq10671 : sK1 = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq13 eq10666 -- forward demodulation 10666,13
  have eq10766 (X0 : G) : (X0 ◇ sKf6) = (finv1 (sK1 ◇ ((sKf6 ◇ X0) ◇ sKf6)) sKf3) := superpose eq10671 eq149 -- superposition 149,10671
  have eq10804 (X0 X1 : G) : (sKf6 ◇ sKf3) = ((((X0 ◇ X0) ◇ sK1) ◇ ((sKf3 ◇ (finv0 sKf3 X1)) ◇ sKf3)) ◇ X1) := superpose eq10671 eq55 -- superposition 55,10671
  have eq10814 : sKf6 = (sKf6 ◇ sKf3) := superpose eq8132 eq10804 -- forward demodulation 10804,8132
  have eq11017 (X0 : G) : sKf6 = ((sKf3 ◇ ((sKf6 ◇ X0) ◇ sKf6)) ◇ (X0 ◇ sKf6)) := superpose eq10814 eq8716 -- backward demodulation 8716,10814
  have eq11069 : (finv1 sKf6 sK1) = (sKf6 ◇ sK1) := superpose eq10814 eq10179 -- backward demodulation 10179,10814
  have eq11220 (X0 : G) : ((((finv0 X0 sK1) ◇ (finv0 (finv0 X0 sK1) sKf6)) ◇ (finv0 X0 sK1)) ◇ sKf6) = (finv1 (sKf6 ◇ X0) (sKf6 ◇ sK1)) := superpose eq11069 eq10254 -- backward demodulation 10254,11069
  have eq11223 (X0 X1 : G) : (finv1 ((sKf3 ◇ (sKf6 ◇ X1)) ◇ X0) X1) = (finv1 (sKf6 ◇ X0) (sKf6 ◇ sK1)) := superpose eq11069 eq10257 -- backward demodulation 10257,11069
  have eq11224 (X0 X1 : G) : (((sKf3 ◇ (sKf6 ◇ X1)) ◇ X0) ◇ (finv1 (sKf6 ◇ X0) (sKf6 ◇ sK1))) = X1 := superpose eq11069 eq10258 -- backward demodulation 10258,11069
  have eq11298 (X0 X1 X2 : G) : ((X0 ◇ (((finv0 X1 (finv1 (sKf6 ◇ (sKf3 ◇ (sKf6 ◇ X0))) (sKf6 ◇ sK1))) ◇ X2) ◇ (finv0 X1 (finv1 (sKf6 ◇ (sKf3 ◇ (sKf6 ◇ X0))) (sKf6 ◇ sK1))))) ◇ (X2 ◇ (finv0 X1 (finv1 (sKf6 ◇ (sKf3 ◇ (sKf6 ◇ X0))) (sKf6 ◇ sK1))))) = X1 := superpose eq11069 eq10332 -- backward demodulation 10332,11069
  have eq12941 : sKf6 = ((sKf6 ◇ (finv1 sKf4 sKf3)) ◇ ((sK0 ◇ sKf3) ◇ sKf3)) := superpose eq7032 eq8145 -- superposition 8145,7032
  have eq13546 (X0 : G) : ((((finv0 X0 sK1) ◇ (finv0 (finv0 X0 sK1) sKf6)) ◇ (finv0 X0 sK1)) ◇ sKf6) = (finv1 (sK1 ◇ X0) sKf3) := superpose eq2693 eq10766 -- superposition 10766,2693
  have eq13550 (X0 : G) : (finv1 (sKf6 ◇ X0) (sKf6 ◇ sK1)) = (finv1 (sK1 ◇ X0) sKf3) := superpose eq11220 eq13546 -- forward demodulation 13546,11220
  have eq13555 (X0 : G) : ((((finv0 X0 sK1) ◇ (finv0 (finv0 X0 sK1) sKf6)) ◇ (finv0 X0 sK1)) ◇ sKf6) = (finv1 (sK1 ◇ X0) sKf3) := superpose eq13550 eq11220 -- backward demodulation 11220,13550
  have eq13558 (X0 X1 : G) : (finv1 ((sKf3 ◇ (sKf6 ◇ X1)) ◇ X0) X1) = (finv1 (sK1 ◇ X0) sKf3) := superpose eq13550 eq11223 -- backward demodulation 11223,13550
  have eq13559 (X0 X1 : G) : (((sKf3 ◇ (sKf6 ◇ X1)) ◇ X0) ◇ (finv1 (sK1 ◇ X0) sKf3)) = X1 := superpose eq13550 eq11224 -- backward demodulation 11224,13550
  have eq13647 (X0 X1 X2 : G) : ((X0 ◇ (((finv0 X1 (finv1 (sK1 ◇ (sKf3 ◇ (sKf6 ◇ X0))) sKf3)) ◇ X2) ◇ (finv0 X1 (finv1 (sK1 ◇ (sKf3 ◇ (sKf6 ◇ X0))) sKf3)))) ◇ (X2 ◇ (finv0 X1 (finv1 (sK1 ◇ (sKf3 ◇ (sKf6 ◇ X0))) sKf3)))) = X1 := superpose eq13550 eq11298 -- backward demodulation 11298,13550
  have eq17062 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1))) = ((((X2 ◇ X2) ◇ X1) ◇ (((((X3 ◇ X3) ◇ sKf3) ◇ (((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)) ◇ X0) ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)))) ◇ X4) ◇ (((X3 ◇ X3) ◇ sKf3) ◇ (((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)) ◇ X0) ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)))))) ◇ (X4 ◇ (((X3 ◇ X3) ◇ sKf3) ◇ (((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)) ◇ X0) ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)))))) := superpose eq7361 eq36 -- superposition 36,7361
  have eq17507 (X0 : G) : ((sK0 ◇ sKf3) ◇ sKf3) = (((sKf3 ◇ sKf6) ◇ (((sKf6 ◇ (finv1 sKf4 sKf3)) ◇ (finv0 (sKf6 ◇ (finv1 sKf4 sKf3)) X0)) ◇ (sKf6 ◇ (finv1 sKf4 sKf3)))) ◇ X0) := superpose eq12941 eq141 -- superposition 141,12941
  have eq17511 (X0 : G) : ((sK0 ◇ sKf3) ◇ sKf3) = ((sK1 ◇ (((sKf6 ◇ (finv1 sKf4 sKf3)) ◇ (finv0 (sKf6 ◇ (finv1 sKf4 sKf3)) X0)) ◇ (sKf6 ◇ (finv1 sKf4 sKf3)))) ◇ X0) := superpose eq7715 eq17507 -- forward demodulation 17507,7715
  have eq17908 : sKf3 = ((sKf3 ◇ (finv1 sKf4 sKf3)) ◇ ((sK0 ◇ sKf3) ◇ sKf3)) := superpose eq7032 eq6339 -- superposition 6339,7032
  have eq18214 (X0 : G) : ((sK0 ◇ sKf3) ◇ sKf3) = (((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ (finv1 sKf4 sKf3)) ◇ X0) ◇ (sKf3 ◇ (finv1 sKf4 sKf3)))) ◇ (X0 ◇ (sKf3 ◇ (finv1 sKf4 sKf3)))) := superpose eq17908 eq35 -- superposition 35,17908
  have eq18232 (X0 : G) : ((sK0 ◇ sKf3) ◇ sKf3) = ((sKf3 ◇ (((sKf3 ◇ (finv1 sKf4 sKf3)) ◇ X0) ◇ (sKf3 ◇ (finv1 sKf4 sKf3)))) ◇ (X0 ◇ (sKf3 ◇ (finv1 sKf4 sKf3)))) := superpose eq6744 eq18214 -- forward demodulation 18214,6744
  have eq18676 (X0 : G) : sKf6 = ((sKf3 ◇ X0) ◇ ((((finv0 X0 sK1) ◇ (finv0 (finv0 X0 sK1) sKf6)) ◇ (finv0 X0 sK1)) ◇ sKf6)) := superpose eq2693 eq11017 -- superposition 11017,2693
  have eq18778 (X0 : G) : sKf6 = ((sKf3 ◇ X0) ◇ (finv1 (sK1 ◇ X0) sKf3)) := superpose eq13555 eq18676 -- forward demodulation 18676,13555
  have eq18865 (X0 X1 : G) : (finv1 (sK1 ◇ X0) sKf3) = (((sKf3 ◇ sKf6) ◇ (((sKf3 ◇ X0) ◇ (finv0 (sKf3 ◇ X0) X1)) ◇ (sKf3 ◇ X0))) ◇ X1) := superpose eq18778 eq141 -- superposition 141,18778
  have eq18871 (X0 X1 : G) : (finv1 (sK1 ◇ X0) sKf3) = ((sK1 ◇ (((sKf3 ◇ X0) ◇ (finv0 (sKf3 ◇ X0) X1)) ◇ (sKf3 ◇ X0))) ◇ X1) := superpose eq7715 eq18865 -- forward demodulation 18865,7715
  have eq22115 (X0 : G) : (finv1 sKf6 X0) = (finv1 (sK1 ◇ (finv1 (sK1 ◇ (sKf6 ◇ X0)) sKf3)) sKf3) := superpose eq18778 eq13558 -- superposition 13558,18778
  have eq22156 (X0 : G) : (sKf6 ◇ (finv1 (sK1 ◇ (finv1 (sK1 ◇ (sKf6 ◇ X0)) sKf3)) sKf3)) = X0 := superpose eq18778 eq13559 -- superposition 13559,18778
  have eq22205 (X0 : G) : (sKf6 ◇ (finv1 sKf6 X0)) = X0 := superpose eq22115 eq22156 -- forward demodulation 22156,22115
  have eq22219 (X0 X1 : G) : (finv1 sKf6 X0) = ((((X1 ◇ X1) ◇ X0) ◇ sKf3) ◇ sK1) := superpose eq22205 eq8678 -- superposition 8678,22205
  have eq24798 (X0 X1 : G) : (X0 ◇ sK1) = (finv1 sKf6 (((finv0 X0 (X1 ◇ X1)) ◇ (finv0 (finv0 X0 (X1 ◇ X1)) sKf3)) ◇ (finv0 X0 (X1 ◇ X1)))) := superpose eq1736 eq22219 -- superposition 22219,1736
  have eq24801 (X0 : G) : (X0 ◇ sK1) = (finv1 sKf6 ((X0 ◇ (finv0 X0 sKf3)) ◇ X0)) := superpose eq55 eq22219 -- superposition 22219,55
  have eq24839 (X0 X1 : G) : (X0 ◇ sK1) = ((finv0 X0 (X1 ◇ X1)) ◇ sK1) := superpose eq24801 eq24798 -- forward demodulation 24798,24801
  have eq25052 (X0 : G) : (sK1 ◇ sK1) = (X0 ◇ X0) := superpose eq24839 eq10 -- superposition 10,24839
  have eq25085 (X0 : G) : sKf3 = (X0 ◇ X0) := superpose eq13 eq25052 -- forward demodulation 25052,13
  have eq26780 (X0 X2 X3 X4 : G) : (sKf3 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3)) = (((sKf3 ◇ X2) ◇ (((((X3 ◇ X3) ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))) ◇ X4) ◇ (((X3 ◇ X3) ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))))) ◇ (X4 ◇ (((X3 ◇ X3) ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))))) := superpose eq25085 eq7218 -- backward demodulation 7218,25085
  have eq28854 (X0 X1 X3 X4 : G) : (X0 ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1))) = (((sKf3 ◇ X1) ◇ (((((X3 ◇ X3) ◇ sKf3) ◇ (((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)) ◇ X0) ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)))) ◇ X4) ◇ (((X3 ◇ X3) ◇ sKf3) ◇ (((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)) ◇ X0) ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)))))) ◇ (X4 ◇ (((X3 ◇ X3) ◇ sKf3) ◇ (((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)) ◇ X0) ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)))))) := superpose eq25085 eq17062 -- backward demodulation 17062,25085
  have eq32619 (X0 X1 X4 : G) : (X0 ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1))) = (((sKf3 ◇ X1) ◇ ((((sKf3 ◇ sKf3) ◇ (((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)) ◇ X0) ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)))) ◇ X4) ◇ ((sKf3 ◇ sKf3) ◇ (((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)) ◇ X0) ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)))))) ◇ (X4 ◇ ((sKf3 ◇ sKf3) ◇ (((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)) ◇ X0) ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)))))) := superpose eq25085 eq28854 -- forward demodulation 28854,25085
  have eq34294 (X0 X2 X4 : G) : (sKf3 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3)) = (((sKf3 ◇ X2) ◇ ((((sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))) ◇ X4) ◇ ((sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))))) ◇ (X4 ◇ ((sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))))) := superpose eq25085 eq26780 -- forward demodulation 26780,25085
  have eq36297 (X0 X1 X4 : G) : (X0 ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1))) = (((sKf3 ◇ X1) ◇ (((sKf3 ◇ (((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)) ◇ X0) ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)))) ◇ X4) ◇ (sKf3 ◇ (((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)) ◇ X0) ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)))))) ◇ (X4 ◇ (sKf3 ◇ (((sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)) ◇ X0) ◇ (sKf6 ◇ ((sK1 ◇ (finv0 sK1 X1)) ◇ sK1)))))) := superpose eq25085 eq32619 -- forward demodulation 32619,25085
  have eq40530 (X0 : G) : (finv1 X0 sKf3) = X0 := superpose eq25085 eq9 -- superposition 9,25085
  have eq40532 (X0 X1 : G) : (((sKf3 ◇ sKf3) ◇ ((X0 ◇ X1) ◇ X0)) ◇ (X1 ◇ X0)) = X0 := superpose eq25085 eq35 -- superposition 35,25085
  have eq40552 : (sKf3 ◇ sKf4) = ((sKf4 ◇ (finv0 sKf4 sKf3)) ◇ sKf4) := superpose eq25085 eq4753 -- superposition 4753,25085
  have eq40565 (X0 : G) : ((finv1 sKf4 (finv0 sKf4 (sKf3 ◇ (sKf4 ◇ X0)))) ◇ sKf4) = (finv1 sKf3 X0) := superpose eq25085 eq3330 -- superposition 3330,25085
  have eq40566 (X0 : G) : (finv1 (sK1 ◇ (sKf3 ◇ (sKf6 ◇ X0))) sKf3) = (finv1 sKf3 X0) := superpose eq25085 eq13558 -- superposition 13558,25085
  have eq40569 (X0 X1 : G) : (finv0 X0 X1) = (((sKf3 ◇ sKf3) ◇ (X1 ◇ (finv0 X0 X1))) ◇ (X0 ◇ (finv0 X0 X1))) := superpose eq25085 eq125 -- superposition 125,25085
  have eq40624 (X0 : G) : ((finv1 sKf4 (finv0 sKf4 X0)) ◇ sKf4) = (finv1 ((sKf3 ◇ sKf3) ◇ X0) sKf4) := superpose eq25085 eq3330 -- superposition 3330,25085
  have eq40637 : (sKf7 ◇ sKf5) = (finv1 ((sKf3 ◇ sKf3) ◇ (sKf8 ◇ sKf5)) sKf5) := superpose eq25085 eq393 -- superposition 393,25085
  have eq40654 : (sKf7 ◇ sKf5) = (finv1 (sKf3 ◇ (sKf8 ◇ sKf5)) sKf5) := superpose eq25085 eq40637 -- forward demodulation 40637,25085
  have eq40656 (X0 : G) : ((finv1 sKf4 (finv0 sKf4 X0)) ◇ sKf4) = (finv1 (sKf3 ◇ X0) sKf4) := superpose eq25085 eq40624 -- forward demodulation 40624,25085
  have eq40701 (X0 X1 : G) : (finv0 X0 X1) = ((sKf3 ◇ (X1 ◇ (finv0 X0 X1))) ◇ (X0 ◇ (finv0 X0 X1))) := superpose eq25085 eq40569 -- forward demodulation 40569,25085
  have eq40709 (X0 X1 X2 : G) : ((X0 ◇ (((finv0 X1 (finv1 sKf3 X0)) ◇ X2) ◇ (finv0 X1 (finv1 sKf3 X0)))) ◇ (X2 ◇ (finv0 X1 (finv1 sKf3 X0)))) = X1 := superpose eq40566 eq13647 -- backward demodulation 13647,40566
  have eq40728 : (sK0 ◇ sKf3) = (sKf3 ◇ sKf4) := superpose eq7136 eq40552 -- forward demodulation 40552,7136
  have eq40755 (X0 X1 : G) : ((sKf3 ◇ ((X0 ◇ X1) ◇ X0)) ◇ (X1 ◇ X0)) = X0 := superpose eq25085 eq40532 -- forward demodulation 40532,25085
  have eq40805 (X0 X1 : G) : (sK1 ◇ X0) = ((sK1 ◇ (((sKf3 ◇ X0) ◇ (finv0 (sKf3 ◇ X0) X1)) ◇ (sKf3 ◇ X0))) ◇ X1) := superpose eq40530 eq18871 -- backward demodulation 18871,40530
  have eq40901 (X0 : G) : (X0 ◇ sKf3) = (sKf3 ◇ ((sKf3 ◇ X0) ◇ sKf3)) := superpose eq40530 eq6337 -- backward demodulation 6337,40530
  have eq40908 (X0 : G) : (X0 ◇ sK1) = (sKf6 ◇ ((sK1 ◇ X0) ◇ sK1)) := superpose eq40530 eq7360 -- backward demodulation 7360,40530
  have eq40953 (X0 : G) : ((sK0 ◇ sKf3) ◇ sKf3) = ((sK1 ◇ (((sKf6 ◇ sKf4) ◇ (finv0 (sKf6 ◇ sKf4) X0)) ◇ (sKf6 ◇ sKf4))) ◇ X0) := superpose eq40530 eq17511 -- backward demodulation 17511,40530
  have eq40962 (X0 : G) : ((sK0 ◇ sKf3) ◇ sKf3) = ((sKf3 ◇ (((sKf3 ◇ sKf4) ◇ X0) ◇ (sKf3 ◇ sKf4))) ◇ (X0 ◇ (sKf3 ◇ sKf4))) := superpose eq40530 eq18232 -- backward demodulation 18232,40530
  have eq41142 (X0 : G) : (finv1 sKf3 X0) = (finv1 (sKf3 ◇ (sKf3 ◇ (sKf4 ◇ X0))) sKf4) := superpose eq40656 eq40565 -- backward demodulation 40565,40656
  have eq41150 (X0 : G) : ((finv1 sKf4 X0) ◇ sKf4) = (finv1 (sKf3 ◇ (X0 ◇ sKf4)) sKf4) := superpose eq40656 eq3394 -- backward demodulation 3394,40656
  have eq41205 (X0 : G) : (finv0 X0 sKf3) = X0 := superpose eq40701 eq6992 -- backward demodulation 6992,40701
  have eq41735 : (sKf3 ◇ sKf4) = ((sK0 ◇ sKf3) ◇ sKf3) := superpose eq40755 eq40962 -- forward demodulation 40962,40755
  have eq41743 (X0 : G) : ((sKf3 ◇ sKf4) ◇ sKf3) = ((sK1 ◇ (((sKf6 ◇ sKf4) ◇ (finv0 (sKf6 ◇ sKf4) X0)) ◇ (sKf6 ◇ sKf4))) ◇ X0) := superpose eq40728 eq40953 -- forward demodulation 40953,40728
  have eq41898 (X0 X1 X4 : G) : (X0 ◇ ((finv0 sK1 X1) ◇ sK1)) = (((sKf3 ◇ X1) ◇ (((sKf3 ◇ ((((finv0 sK1 X1) ◇ sK1) ◇ X0) ◇ ((finv0 sK1 X1) ◇ sK1))) ◇ X4) ◇ (sKf3 ◇ ((((finv0 sK1 X1) ◇ sK1) ◇ X0) ◇ ((finv0 sK1 X1) ◇ sK1))))) ◇ (X4 ◇ (sKf3 ◇ ((((finv0 sK1 X1) ◇ sK1) ◇ X0) ◇ ((finv0 sK1 X1) ◇ sK1))))) := superpose eq40908 eq36297 -- backward demodulation 36297,40908
  have eq41958 (X0 X1 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (finv1 ((sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X1)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))) X1) := superpose eq40901 eq7226 -- backward demodulation 7226,40901
  have eq41965 (X0 X2 X4 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (((sKf3 ◇ X2) ◇ ((((sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))) ◇ X4) ◇ ((sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))))) ◇ (X4 ◇ ((sKf3 ◇ (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ X2)) ◇ (X0 ◇ ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3))))) := superpose eq40901 eq34294 -- backward demodulation 34294,40901
  have eq42547 : (sKf3 ◇ sKf4) = ((sKf3 ◇ sKf4) ◇ sKf3) := superpose eq40728 eq41735 -- forward demodulation 41735,40728
  have eq42595 (X0 X1 X4 : G) : (X0 ◇ X1) = (((sKf3 ◇ X1) ◇ (((sKf3 ◇ ((X1 ◇ X0) ◇ X1)) ◇ X4) ◇ (sKf3 ◇ ((X1 ◇ X0) ◇ X1)))) ◇ (X4 ◇ (sKf3 ◇ ((X1 ◇ X0) ◇ X1)))) := superpose eq10 eq41898 -- forward demodulation 41898,10
  have eq43006 : sK0 = ((sKf3 ◇ sKf4) ◇ sKf3) := superpose eq42547 eq7333 -- backward demodulation 7333,42547
  have eq43033 (X0 : G) : (sKf3 ◇ sKf4) = ((sK1 ◇ (((sKf6 ◇ sKf4) ◇ (finv0 (sKf6 ◇ sKf4) X0)) ◇ (sKf6 ◇ sKf4))) ◇ X0) := superpose eq42547 eq41743 -- backward demodulation 41743,42547
  have eq43323 : sK0 = (sKf3 ◇ sKf4) := superpose eq42547 eq43006 -- forward demodulation 43006,42547
  have eq43931 (X0 : G) : sK0 = ((sK1 ◇ (((sKf6 ◇ sKf4) ◇ (finv0 (sKf6 ◇ sKf4) X0)) ◇ (sKf6 ◇ sKf4))) ◇ X0) := superpose eq43323 eq43033 -- backward demodulation 43033,43323
  have eq44494 (X0 : G) : (((sKf3 ◇ sKf3) ◇ (sKf3 ◇ X0)) ◇ (X0 ◇ X0)) = X0 := superpose eq41205 eq2517 -- superposition 2517,41205
  have eq44519 (X0 : G) : (((sKf3 ◇ sKf3) ◇ (sKf3 ◇ X0)) ◇ sKf3) = X0 := superpose eq25085 eq44494 -- forward demodulation 44494,25085
  have eq44532 (X0 : G) : ((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) = X0 := superpose eq25085 eq44519 -- forward demodulation 44519,25085
  have eq44540 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq44532 eq7331 -- backward demodulation 7331,44532
  have eq44544 (X0 X1 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (finv1 ((sKf3 ◇ (X0 ◇ X1)) ◇ (X0 ◇ X0)) X1) := superpose eq44532 eq41958 -- backward demodulation 41958,44532
  have eq44547 (X0 X2 X4 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (((sKf3 ◇ X2) ◇ ((((sKf3 ◇ (X0 ◇ X2)) ◇ (X0 ◇ X0)) ◇ X4) ◇ ((sKf3 ◇ (X0 ◇ X2)) ◇ (X0 ◇ X0)))) ◇ (X4 ◇ ((sKf3 ◇ (X0 ◇ X2)) ◇ (X0 ◇ X0)))) := superpose eq44532 eq41965 -- backward demodulation 41965,44532
  have eq44551 (X0 X2 X4 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (((sKf3 ◇ X2) ◇ ((((sKf3 ◇ (X0 ◇ X2)) ◇ sKf3) ◇ X4) ◇ ((sKf3 ◇ (X0 ◇ X2)) ◇ sKf3))) ◇ (X4 ◇ ((sKf3 ◇ (X0 ◇ X2)) ◇ sKf3))) := superpose eq25085 eq44547 -- forward demodulation 44547,25085
  have eq44554 (X0 X1 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (finv1 ((sKf3 ◇ (X0 ◇ X1)) ◇ sKf3) X1) := superpose eq25085 eq44544 -- forward demodulation 44544,25085
  have eq44735 (X0 X1 : G) : (((sKf3 ◇ (sKf3 ◇ X1)) ◇ (sKf3 ◇ ((sKf3 ◇ (sK1 ◇ X0)) ◇ sKf6))) ◇ X0) = X1 := superpose eq44540 eq135 -- backward demodulation 135,44540
  have eq44929 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq44540 eq44532 -- backward demodulation 44532,44540
  have eq45046 (X0 : G) : ((sKf3 ◇ (sK1 ◇ X0)) ◇ sKf6) = X0 := superpose eq44540 eq66 -- backward demodulation 66,44540
  have eq45091 (X0 X2 X4 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (((sKf3 ◇ X2) ◇ (((sKf3 ◇ (X0 ◇ X2)) ◇ X4) ◇ (sKf3 ◇ (X0 ◇ X2)))) ◇ (X4 ◇ (sKf3 ◇ (X0 ◇ X2)))) := superpose eq44540 eq44551 -- forward demodulation 44551,44540
  have eq45094 (X0 X1 : G) : ((sKf3 ◇ X0) ◇ sKf3) = (finv1 (sKf3 ◇ (X0 ◇ X1)) X1) := superpose eq44540 eq44554 -- forward demodulation 44554,44540
  have eq45432 (X0 : G) : (finv1 sKf3 X0) = (finv1 (sKf4 ◇ X0) sKf4) := superpose eq44929 eq41142 -- backward demodulation 41142,44929
  have eq45559 (X0 X1 : G) : (((sKf3 ◇ (sKf3 ◇ X1)) ◇ (sKf3 ◇ X0)) ◇ X0) = X1 := superpose eq45046 eq44735 -- forward demodulation 44735,45046
  have eq45695 (X0 X2 X4 : G) : (sKf3 ◇ X0) = (((sKf3 ◇ X2) ◇ (((sKf3 ◇ (X0 ◇ X2)) ◇ X4) ◇ (sKf3 ◇ (X0 ◇ X2)))) ◇ (X4 ◇ (sKf3 ◇ (X0 ◇ X2)))) := superpose eq44540 eq45091 -- forward demodulation 45091,44540
  have eq45698 (X0 X1 : G) : (sKf3 ◇ X0) = (finv1 (sKf3 ◇ (X0 ◇ X1)) X1) := superpose eq44540 eq45094 -- forward demodulation 45094,44540
  have eq45829 (X0 X1 : G) : ((X1 ◇ (sKf3 ◇ X0)) ◇ X0) = X1 := superpose eq44929 eq45559 -- forward demodulation 45559,44929
  have eq45882 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ X0)) := superpose eq45695 eq42595 -- backward demodulation 42595,45695
  have eq45890 (X0 : G) : (sKf3 ◇ X0) = ((finv1 sKf4 X0) ◇ sKf4) := superpose eq45698 eq41150 -- backward demodulation 41150,45698
  have eq45891 : (sKf7 ◇ sKf5) = (sKf3 ◇ sKf8) := superpose eq45698 eq40654 -- backward demodulation 40654,45698
  have eq46047 (X0 X1 X2 : G) : (((X1 ◇ X0) ◇ ((X0 ◇ X2) ◇ X0)) ◇ (X2 ◇ X0)) = X1 := superpose eq45882 eq35 -- backward demodulation 35,45882
  have eq46236 (X0 X1 : G) : (sKf3 ◇ X0) = (finv1 (X1 ◇ X0) X1) := superpose eq45882 eq45698 -- backward demodulation 45698,45882
  have eq47675 (X0 : G) : sK2 = (((sKf3 ◇ sKf5) ◇ (X0 ◇ sKf4)) ◇ (sKf3 ◇ X0)) := superpose eq45890 eq3125 -- backward demodulation 3125,45890
  have eq48704 (X0 : G) : (sKf3 ◇ X0) = (finv1 sKf3 X0) := superpose eq46236 eq45432 -- backward demodulation 45432,46236
  have eq49218 (X0 X1 X2 : G) : ((X0 ◇ (((finv0 X1 (sKf3 ◇ X0)) ◇ X2) ◇ (finv0 X1 (sKf3 ◇ X0)))) ◇ (X2 ◇ (finv0 X1 (sKf3 ◇ X0)))) = X1 := superpose eq48704 eq40709 -- backward demodulation 40709,48704
  have eq50729 (X0 X1 X2 : G) : (finv0 X1 X0) = ((X0 ◇ ((X1 ◇ X2) ◇ X1)) ◇ (X2 ◇ X1)) := superpose eq10 eq46047 -- superposition 46047,10
  have eq50890 (X0 X1 : G) : (finv0 (finv0 X1 (sKf3 ◇ X0)) X0) = X1 := superpose eq50729 eq49218 -- backward demodulation 49218,50729
  have eq50895 (X0 X1 : G) : (finv0 X0 (X1 ◇ X0)) = X1 := superpose eq50729 eq46047 -- backward demodulation 46047,50729
  have eq51050 (X0 X1 : G) : (finv0 (finv0 X1 X0) (sKf3 ◇ X0)) = X1 := superpose eq50729 eq109 -- backward demodulation 109,50729
  have eq54367 (X0 X1 : G) : (sKf3 ◇ X1) = (X0 ◇ (finv0 X0 X1)) := superpose eq51050 eq10 -- superposition 10,51050
  have eq54368 (X0 X1 : G) : (finv0 X0 X1) = (finv1 X0 (sKf3 ◇ X1)) := superpose eq51050 eq34 -- superposition 34,51050
  have eq54466 (X0 : G) : sK0 = ((sK1 ◇ ((sKf3 ◇ X0) ◇ (sKf6 ◇ sKf4))) ◇ X0) := superpose eq54367 eq43931 -- backward demodulation 43931,54367
  have eq54484 (X0 X1 : G) : (sK1 ◇ X0) = ((sK1 ◇ ((sKf3 ◇ X1) ◇ (sKf3 ◇ X0))) ◇ X1) := superpose eq54367 eq40805 -- backward demodulation 40805,54367
  have eq54816 (X0 X1 : G) : (finv0 X1 X0) = (X0 ◇ (sKf3 ◇ X1)) := superpose eq45829 eq50895 -- superposition 50895,45829
  have eq54878 (X0 : G) : sK2 = (finv0 X0 ((sKf3 ◇ sKf5) ◇ (X0 ◇ sKf4))) := superpose eq54816 eq47675 -- backward demodulation 47675,54816
  have eq54913 (X0 X1 : G) : (sK1 ◇ X0) = ((sK1 ◇ (finv0 X0 (sKf3 ◇ X1))) ◇ X1) := superpose eq54816 eq54484 -- backward demodulation 54484,54816
  have eq55475 (X0 X1 : G) : (sKf3 ◇ X0) = (finv1 X1 (finv0 X0 X1)) := superpose eq54816 eq9 -- superposition 9,54816
  have eq55479 (X0 X1 : G) : (finv0 X1 (sKf3 ◇ X0)) = (finv1 X1 (finv0 X0 sKf3)) := superpose eq54816 eq54368 -- superposition 54368,54816
  have eq55486 (X0 X1 : G) : (finv0 X1 (sKf3 ◇ X0)) = (finv1 X1 X0) := superpose eq41205 eq55479 -- forward demodulation 55479,41205
  have eq55497 (X0 X1 : G) : (sK1 ◇ X0) = ((sK1 ◇ (finv1 X0 X1)) ◇ X1) := superpose eq55486 eq54913 -- backward demodulation 54913,55486
  have eq55500 (X0 X1 : G) : (finv0 (finv1 X1 X0) X0) = X1 := superpose eq55486 eq50890 -- backward demodulation 50890,55486
  have eq55618 (X0 X1 : G) : (X0 ◇ (finv1 X0 X1)) = X1 := superpose eq55500 eq10 -- superposition 10,55500
  have eq55619 (X0 X1 : G) : (sKf3 ◇ X1) = ((finv1 X0 X1) ◇ X0) := superpose eq55500 eq54367 -- superposition 54367,55500
  have eq55799 (X0 X1 : G) : (finv1 X1 X0) = (sKf3 ◇ (finv1 X0 X1)) := superpose eq55500 eq55475 -- superposition 55475,55500
  have eq56064 (X0 X1 : G) : ((sKf3 ◇ X0) ◇ X1) = (sKf3 ◇ (finv0 X0 X1)) := superpose eq55475 eq55619 -- superposition 55619,55475
  have eq56265 (X0 : G) : sK0 = ((sK1 ◇ (sKf3 ◇ (finv0 X0 (sKf6 ◇ sKf4)))) ◇ X0) := superpose eq56064 eq54466 -- backward demodulation 54466,56064
  have eq56312 (X0 : G) : sK2 = (finv0 X0 (sKf3 ◇ (finv0 sKf5 (X0 ◇ sKf4)))) := superpose eq56064 eq54878 -- backward demodulation 54878,56064
  have eq56527 (X0 : G) : sK2 = (finv1 X0 (finv0 sKf5 (X0 ◇ sKf4))) := superpose eq55486 eq56312 -- forward demodulation 56312,55486
  have eq56574 (X0 : G) : sK0 = ((finv0 (finv0 X0 (sKf6 ◇ sKf4)) sK1) ◇ X0) := superpose eq54816 eq56265 -- forward demodulation 56265,54816
  have eq57317 (X0 X1 X2 : G) : (finv0 (finv1 X1 X0) X2) = (X2 ◇ (finv1 X0 X1)) := superpose eq55799 eq54816 -- superposition 54816,55799
  have eq57531 (X0 : G) : (X0 ◇ sK2) = (finv0 sKf5 (X0 ◇ sKf4)) := superpose eq56527 eq55618 -- superposition 55618,56527
  have eq57699 (X0 : G) : (X0 ◇ sKf4) = ((X0 ◇ sK2) ◇ sKf5) := superpose eq57531 eq10 -- superposition 10,57531
  have eq58544 : (sKf7 ◇ sKf5) = (sKf6 ◇ sKf4) := superpose eq21 eq57699 -- superposition 57699,21
  have eq58550 : (sKf3 ◇ sKf8) = (sKf6 ◇ sKf4) := superpose eq45891 eq58544 -- forward demodulation 58544,45891
  have eq58556 (X0 : G) : sK0 = ((finv0 (finv0 X0 (sKf3 ◇ sKf8)) sK1) ◇ X0) := superpose eq58550 eq56574 -- backward demodulation 56574,58550
  have eq58562 (X0 : G) : sK0 = ((finv0 (finv1 X0 sKf8) sK1) ◇ X0) := superpose eq55486 eq58556 -- forward demodulation 58556,55486
  have eq58566 (X0 : G) : sK0 = ((sK1 ◇ (finv1 sKf8 X0)) ◇ X0) := superpose eq57317 eq58562 -- forward demodulation 58562,57317
  have eq58569 : sK0 = (sK1 ◇ sKf8) := superpose eq55497 eq58566 -- forward demodulation 58566,55497
  have eq58572 : sK0 = sKf9 := superpose eq25 eq58569 -- forward demodulation 58569,25
  have eq58575 : sK0 ≠ sK0 := superpose eq58572 eq26 -- backward demodulation 26,58572
  subsumption eq58575 rfl

end HNAllLaws

#print axioms HNAllLaws.Equation125133271_implies_Equation42323216
