import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation121886596_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation121886596 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X4)))) ◇ (X4 ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X2 ◇ (X3 ◇ X0))) ◇ ((X5 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X5))) ◇ X2)) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ ((X5 ◇ X5) ◇ (X6 ◇ X6))))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X4 ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X2 : G) : (X0 ◇ (X2 ◇ X2)) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X4 ◇ ((X5 ◇ X5) ◇ ((X6 ◇ X6) ◇ (X3 ◇ (X0 ◇ ((X7 ◇ X7) ◇ X2)))))))) ◇ X0) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq13 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X4 ◇ X2)) = ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ (X5 ◇ X5)))) := superpose eq11 eq9 -- forward demodulation 9,11
  have eq14 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X4 ◇ X2)) = ((X3 ◇ X3) ◇ (X4 ◇ X0)) := superpose eq11 eq13 -- forward demodulation 13,11
  have eq18 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X3 ◇ (X1 ◇ ((X2 ◇ X2) ◇ X3)))) = X1 := superpose eq11 eq6 -- superposition 6,11
  have eq20 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X3 ◇ X3) ◇ X2)) = X0 := superpose eq11 eq6 -- superposition 6,11
  have eq21 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ X3) = (((X1 ◇ X1) ◇ X0) ◇ (X3 ◇ X0)) := superpose eq11 eq6 -- superposition 6,11
  have eq31 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ X7) ◇ (X6 ◇ (X3 ◇ X2))) = (((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) ◇ (X6 ◇ (X5 ◇ X5))) := superpose eq14 eq14 -- superposition 14,14
  have eq32 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ (X3 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2)))) = (X0 ◇ (X3 ◇ X2)) := superpose eq6 eq14 -- superposition 14,6
  have eq49 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X4 ◇ X4) ◇ (X5 ◇ (X3 ◇ X2))) ◇ ((X6 ◇ X6) ◇ X5)) = ((X7 ◇ X7) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) := superpose eq14 eq14 -- superposition 14,14
  have eq74 (X0 X1 X2 X3 X7 : G) : (X3 ◇ X2) = ((X7 ◇ X7) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) := superpose eq20 eq49 -- forward demodulation 49,20
  have eq76 (X0 X1 X2 X3 X4 X6 X7 : G) : ((X7 ◇ X7) ◇ (X6 ◇ (X3 ◇ X2))) = (((X4 ◇ X4) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1))) ◇ X6) := superpose eq11 eq31 -- forward demodulation 31,11
  have eq80 (X2 X3 X6 X7 : G) : ((X7 ◇ X7) ◇ (X6 ◇ (X3 ◇ X2))) = ((X3 ◇ X2) ◇ X6) := superpose eq74 eq76 -- forward demodulation 76,74
  have eq90 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X3 ◇ X3) ◇ (X2 ◇ (X0 ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))))) := superpose eq6 eq18 -- superposition 18,6
  have eq92 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq11 eq18 -- superposition 18,11
  have eq95 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq18 eq18 -- superposition 18,18
  have eq117 (X1 X2 : G) : (X1 ◇ X1) = (X2 ◇ X2) := superpose eq11 eq95 -- forward demodulation 95,11
  have eq121 (X0 X1 X2 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ (X2 ◇ (X5 ◇ X5))) := superpose eq32 eq90 -- forward demodulation 90,32
  have eq133 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ X2) := superpose eq11 eq121 -- forward demodulation 121,11
  have eq139 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ ((X5 ◇ X5) ◇ X6)))) = (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ ((X7 ◇ ((X6 ◇ X4) ◇ ((X8 ◇ X8) ◇ X7))) ◇ X2)) := superpose eq6 eq8 -- superposition 8,6
  have eq140 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X5 ◇ X5) ◇ (X6 ◇ X2)) = (((X3 ◇ X3) ◇ (X4 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2)))) ◇ ((X7 ◇ ((X1 ◇ X6) ◇ ((X8 ◇ X8) ◇ X7))) ◇ X4)) := superpose eq14 eq8 -- superposition 8,14
  have eq232 (X0 X1 X2 X4 X5 X6 X7 X8 : G) : ((X5 ◇ X5) ◇ (X6 ◇ X2)) = ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ X4) ◇ ((X7 ◇ ((X1 ◇ X6) ◇ ((X8 ◇ X8) ◇ X7))) ◇ X4)) := superpose eq80 eq140 -- forward demodulation 140,80
  have eq233 (X0 X2 X3 X4 X5 X6 X7 X8 : G) : ((X3 ◇ X3) ◇ (X4 ◇ (X0 ◇ ((X5 ◇ X5) ◇ X6)))) = ((X0 ◇ X2) ◇ ((X7 ◇ ((X6 ◇ X4) ◇ ((X8 ◇ X8) ◇ X7))) ◇ X2)) := superpose eq133 eq139 -- forward demodulation 139,133
  have eq255 (X1 X2 X4 X5 X6 X7 X8 : G) : ((X5 ◇ X5) ◇ (X6 ◇ X2)) = (((X2 ◇ X1) ◇ X4) ◇ ((X7 ◇ ((X1 ◇ X6) ◇ ((X8 ◇ X8) ◇ X7))) ◇ X4)) := superpose eq133 eq232 -- forward demodulation 232,133
  have eq256 (X0 X2 X4 X6 X7 X8 : G) : ((X0 ◇ X2) ◇ ((X7 ◇ ((X6 ◇ X4) ◇ ((X8 ◇ X8) ◇ X7))) ◇ X2)) = (X0 ◇ (X4 ◇ X6)) := superpose eq32 eq233 -- forward demodulation 233,32
  have eq265 (X1 X2 X4 X6 X7 X8 : G) : (X2 ◇ X6) = (((X2 ◇ X1) ◇ X4) ◇ ((X7 ◇ ((X1 ◇ X6) ◇ ((X8 ◇ X8) ◇ X7))) ◇ X4)) := superpose eq133 eq255 -- forward demodulation 255,133
  have eq267 (X1 X2 X6 : G) : (X2 ◇ X6) = ((X2 ◇ X1) ◇ (X6 ◇ X1)) := superpose eq256 eq265 -- forward demodulation 265,256
  have eq313 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq117 eq7 -- superposition 7,117
  have eq344 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq267 eq313 -- forward demodulation 313,267
  have eq750 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X1 ◇ (X5 ◇ ((X6 ◇ X6) ◇ X0))))) = (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ X5) := superpose eq11 eq12 -- superposition 12,11
  have eq792 (X0 X1 X3 X4 X5 X6 : G) : ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ (X1 ◇ (X5 ◇ ((X6 ◇ X6) ◇ X0))))) = ((X1 ◇ X0) ◇ X5) := superpose eq133 eq750 -- forward demodulation 750,133
  have eq878 (X0 X1 X4 X5 X6 : G) : ((X1 ◇ X0) ◇ X5) = ((X1 ◇ (X5 ◇ ((X6 ◇ X6) ◇ X0))) ◇ (X4 ◇ X4)) := superpose eq80 eq792 -- forward demodulation 792,80
  have eq954 (X0 X1 X5 X6 : G) : (X1 ◇ (X5 ◇ ((X6 ◇ X6) ◇ X0))) = ((X1 ◇ X0) ◇ X5) := superpose eq11 eq878 -- forward demodulation 878,11
  have eq2054 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK1 ◇ X1)))) := superpose eq21 eq344 -- superposition 344,21
  have eq2278 (X0 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq267 eq2054 -- forward demodulation 2054,267
  have eq2450 (X2 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((X2 ◇ X2) ◇ sK0)) := superpose eq954 eq2278 -- forward demodulation 2278,954
  subsumption eq2450 eq92

theorem Equation42323216_implies_Equation121886596 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation121886596 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation122350887_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation122350887 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ (X0 ◇ (X1 ◇ X3)))) ◇ (X3 ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq10 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ ((X4 ◇ X3) ◇ (X0 ◇ (X3 ◇ X1)))) = (((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ X0)) ◇ (X4 ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq34 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ (X2 ◇ (X0 ◇ X3)))) = ((X4 ◇ X4) ◇ ((X1 ◇ X4) ◇ (X2 ◇ (X4 ◇ X3)))) := superpose eq10 eq10 -- superposition 10,10
  have eq35 (X0 X1 X2 X3 : G) : (X3 ◇ X2) = (((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ X2)) ◇ (X3 ◇ X1))) ◇ ((X2 ◇ X0) ◇ X2)) := superpose eq10 eq6 -- superposition 6,10
  have eq36 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ X2)) ◇ (X3 ◇ X1)) ◇ (X0 ◇ X3)) = X2 := superpose eq10 eq6 -- superposition 6,10
  have eq41 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ ((X2 ◇ (X3 ◇ X1)) ◇ (X0 ◇ X3)))) = X2 := superpose eq10 eq6 -- superposition 6,10
  have eq88 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = ((X1 ◇ X1) ◇ ((((X0 ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2)) ◇ X1) ◇ (X0 ◇ (X1 ◇ (X3 ◇ X4))))) := superpose eq41 eq41 -- superposition 41,41
  have eq98 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ (X3 ◇ X2)) ◇ (X1 ◇ X3)) = ((X0 ◇ (X4 ◇ X2)) ◇ (X1 ◇ X4)) := superpose eq41 eq36 -- superposition 36,41
  have eq99 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (X2 ◇ X4)) = ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ (((X0 ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)) ◇ (X1 ◇ X5)))) := superpose eq41 eq10 -- superposition 10,41
  have eq100 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X1) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ (X1 ◇ X3))) = ((((X1 ◇ X1) ◇ X0) ◇ (X4 ◇ X1)) ◇ (X1 ◇ X4)) := superpose eq41 eq36 -- superposition 36,41
  have eq1605 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ ((((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ X0)) ◇ (X1 ◇ X3))) = X2 := superpose eq100 eq36 -- superposition 36,100
  have eq1766 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X3) ◇ (X0 ◇ (X3 ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ (X3 ◇ X3)))))) = X1 := superpose eq1605 eq1605 -- superposition 1605,1605
  have eq1770 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X2) = ((X4 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ (X0 ◇ X3))) := superpose eq98 eq1605 -- superposition 1605,98
  have eq2163 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X2) = ((X4 ◇ X1) ◇ ((X0 ◇ X1) ◇ (((X1 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X1 ◇ X3)))) := superpose eq100 eq1770 -- superposition 1770,100
  have eq2628 (X0 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) = X0 := superpose eq2163 eq1766 -- superposition 1766,2163
  have eq2740 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq2628 eq1770 -- superposition 1770,2628
  have eq2750 (X0 X1 : G) : ((X0 ◇ (X1 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X1)) = X0 := superpose eq2628 eq36 -- superposition 36,2628
  have eq2751 (X0 X1 X2 : G) : (X0 ◇ (X2 ◇ (X0 ◇ X0))) = ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ (X0 ◇ (X1 ◇ (X0 ◇ X0))))) := superpose eq2628 eq10 -- superposition 10,2628
  have eq2753 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq2628 eq1605 -- superposition 1605,2628
  have eq2895 (X0 X1 X2 : G) : (X1 ◇ (X2 ◇ (X0 ◇ X0))) = ((X1 ◇ X0) ◇ ((X2 ◇ X0) ◇ (X0 ◇ (X0 ◇ (X0 ◇ X0))))) := superpose eq2750 eq2163 -- superposition 2163,2750
  have eq2956 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ (X2 ◇ ((X0 ◇ X0) ◇ X3))) ◇ (X4 ◇ X2)) = ((X1 ◇ X0) ◇ (X4 ◇ (X0 ◇ (X3 ◇ (X0 ◇ X0))))) := superpose eq2750 eq98 -- superposition 98,2750
  have eq3030 (X0 : G) : ((X0 ◇ ((X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) = X0 := superpose eq2740 eq2750 -- superposition 2750,2740
  have eq3151 (X0 : G) : ((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))))) ◇ (X0 ◇ X0)) = X0 := superpose eq2956 eq3030 -- forward demodulation 3030,2956
  have eq3178 (X0 : G) : ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = X0 := superpose eq2753 eq3151 -- forward demodulation 3151,2753
  have eq3197 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ ((X0 ◇ X1) ◇ (X0 ◇ (X1 ◇ (X0 ◇ X0))))) := superpose eq3178 eq88 -- superposition 88,3178
  have eq3199 (X0 X1 : G) : ((X0 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X0 := superpose eq3178 eq98 -- superposition 98,3178
  have eq3200 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq3178 eq41 -- superposition 41,3178
  have eq3301 (X0 : G) : (X0 ◇ X0) = (X0 ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq2751 eq3197 -- forward demodulation 3197,2751
  have eq3330 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0)))) := superpose eq3178 eq3199 -- superposition 3199,3178
  have eq3376 (X0 X1 X2 : G) : (X1 ◇ (X2 ◇ X0)) = ((X1 ◇ X0) ◇ ((X2 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0)))) := superpose eq3199 eq2163 -- superposition 2163,3199
  have eq3470 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq3376 eq3330 -- forward demodulation 3330,3376
  have eq3491 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ (X0 ◇ X0))))) := superpose eq3200 eq2163 -- superposition 2163,3200
  have eq3508 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ X0)) = (((X0 ◇ X0) ◇ ((X2 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X1 ◇ X2)) := superpose eq3200 eq10 -- superposition 10,3200
  have eq3515 (X0 X1 X2 : G) : (X0 ◇ (X2 ◇ (X0 ◇ X0))) = (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)) := superpose eq3200 eq98 -- superposition 98,3200
  have eq3525 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (X2 ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1)) = X2 := superpose eq3200 eq6 -- superposition 6,3200
  have eq3609 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (X2 ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1)) = X2 := superpose eq3470 eq3525 -- forward demodulation 3525,3470
  have eq3616 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X2 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X1 ◇ X2)) = (X0 ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq3515 eq3508 -- forward demodulation 3508,3515
  have eq3620 (X0 X1 : G) : (X1 ◇ X0) = (X1 ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq2895 eq3491 -- forward demodulation 3491,2895
  have eq3649 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X1)) = X0 := superpose eq3301 eq6 -- superposition 6,3301
  have eq3651 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ (X0 ◇ (X1 ◇ (X0 ◇ X0))))) = ((X0 ◇ X0) ◇ ((X2 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq3301 eq34 -- superposition 34,3301
  have eq3821 (X0 X2 : G) : (X0 ◇ (X2 ◇ (X0 ◇ X0))) = ((X0 ◇ X0) ◇ ((X2 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq2751 eq3651 -- forward demodulation 3651,2751
  have eq3823 (X0 : G) : (X0 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) = X0 := superpose eq3616 eq3649 -- forward demodulation 3649,3616
  have eq3859 (X0 : G) : (X0 ◇ (X0 ◇ (X0 ◇ (X0 ◇ X0)))) = X0 := superpose eq3515 eq3823 -- forward demodulation 3823,3515
  have eq3869 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq3620 eq3859 -- forward demodulation 3859,3620
  have eq3937 (X0 X1 X2 X3 : G) : ((X1 ◇ X0) ◇ (X3 ◇ X0)) = ((X1 ◇ (X2 ◇ (X0 ◇ X0))) ◇ (X3 ◇ X2)) := superpose eq3869 eq98 -- superposition 98,3869
  have eq3940 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (X2 ◇ (X0 ◇ X0))) = ((X3 ◇ X3) ◇ ((X2 ◇ X3) ◇ (((X1 ◇ X0) ◇ (X4 ◇ X0)) ◇ (X3 ◇ X4)))) := superpose eq3869 eq99 -- superposition 99,3869
  have eq3993 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = ((((X1 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2)) := superpose eq3869 eq36 -- superposition 36,3869
  have eq4000 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = ((X1 ◇ (X2 ◇ (X1 ◇ X1))) ◇ (X1 ◇ X2)) := superpose eq3515 eq3993 -- forward demodulation 3993,3515
  have eq4047 (X0 X1 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq3937 eq4000 -- forward demodulation 4000,3937
  have eq4055 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq3470 eq4047 -- forward demodulation 4047,3470
  have eq4080 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X0))) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0))) := superpose eq3470 eq35 -- superposition 35,3470
  have eq4096 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X0)) = ((X2 ◇ X2) ◇ ((X1 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X3 ◇ X0)) ◇ (X2 ◇ X3)))) := superpose eq3470 eq99 -- superposition 99,3470
  have eq4102 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) := superpose eq3470 eq88 -- superposition 88,3470
  have eq4235 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X0 ◇ X1) ◇ (((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) := superpose eq3821 eq4102 -- forward demodulation 4102,3821
  have eq4238 (X0 X1 : G) : (X0 ◇ (X1 ◇ (X0 ◇ X0))) = ((X0 ◇ X0) ◇ (X1 ◇ X0)) := superpose eq3940 eq4096 -- forward demodulation 4096,3940
  have eq4248 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq3609 eq4080 -- forward demodulation 4080,3609
  have eq4278 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X0 ◇ X1) ◇ ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2)) ◇ (X1 ◇ X1))) := superpose eq4055 eq4235 -- forward demodulation 4235,4055
  have eq4301 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq1770 eq4278 -- forward demodulation 4278,1770
  have eq4421 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (X2 ◇ (X3 ◇ X3))) = ((X4 ◇ X4) ◇ ((X2 ◇ X4) ◇ (((X1 ◇ X0) ◇ (X5 ◇ X0)) ◇ (X4 ◇ X5)))) := superpose eq4248 eq99 -- superposition 99,4248
  have eq4433 (X0 X1 X2 X3 : G) : (X0 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ (X3 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X3))) = X2 := superpose eq4248 eq1605 -- superposition 1605,4248
  have eq4465 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ X2)) = ((X0 ◇ (X3 ◇ X2)) ◇ (X1 ◇ X3)) := superpose eq4248 eq98 -- superposition 98,4248
  have eq4482 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (X4 ◇ X2)) = ((X3 ◇ X3) ◇ ((X4 ◇ X3) ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)))) := superpose eq4248 eq99 -- superposition 99,4248
  have eq4543 (X0 X1 X2 : G) : (X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ ((X1 ◇ X1) ◇ X0))) = X2 := superpose eq4465 eq4433 -- forward demodulation 4433,4465
  have eq4554 (X0 X1 X2 X3 : G) : (X1 ◇ (X2 ◇ (X3 ◇ X3))) = ((X1 ◇ X0) ◇ (X2 ◇ X0)) := superpose eq4482 eq4421 -- forward demodulation 4421,4482
  have eq4622 (X0 X1 X2 : G) : (X0 ◇ (((X1 ◇ (X1 ◇ (X1 ◇ X1))) ◇ X2) ◇ ((X1 ◇ X1) ◇ X0))) = X2 := superpose eq4238 eq4543 -- forward demodulation 4543,4238
  have eq4627 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X1 ◇ X0) ◇ (X2 ◇ X0)) := superpose eq4248 eq4554 -- forward demodulation 4554,4248
  have eq4669 (X0 X1 X2 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X0))) = X2 := superpose eq3620 eq4622 -- forward demodulation 4622,3620
  have eq5006 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq4301 eq7 -- superposition 7,4301
  have eq5007 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq4627 eq5006 -- forward demodulation 5006,4627
  subsumption eq5007 eq4669

theorem Equation42323216_implies_Equation122350887 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation122350887 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation122355028_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation122355028 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ (X3 ◇ X1)))) ◇ (X1 ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ ((X3 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X4) ◇ (X0 ◇ (X4 ◇ X1))))) ◇ (X5 ◇ X0))) ◇ ((X1 ◇ X2) ◇ X3)) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ ((X1 ◇ X4) ◇ (X0 ◇ (X4 ◇ X3)))) = (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) ◇ (X1 ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq35 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X0)))) = ((X0 ◇ X0) ◇ ((X1 ◇ X4) ◇ (X3 ◇ (X4 ◇ X0)))) := superpose eq10 eq10 -- superposition 10,10
  have eq36 (X0 X1 X2 X3 : G) : (X0 ◇ X3) = ((((X3 ◇ X2) ◇ (X3 ◇ X2)) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X2)) ◇ (X0 ◇ X1))) ◇ ((X3 ◇ X2) ◇ X2)) := superpose eq10 eq6 -- superposition 6,10
  have eq37 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq42 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)))) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq167 (X0 X1 X2 : G) : (X1 ◇ X2) = ((((X2 ◇ X0) ◇ (X2 ◇ X0)) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2)))) := superpose eq6 eq9 -- superposition 9,6
  have eq716 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X5) ◇ (X3 ◇ (X5 ◇ X0))) = ((((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X0))))) ◇ (X4 ◇ X0)) ◇ (X0 ◇ X4)) := superpose eq35 eq37 -- superposition 37,35
  have eq759 (X0 X1 X2 X3 X5 : G) : ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X0))) = ((X1 ◇ X5) ◇ (X3 ◇ (X5 ◇ X0))) := superpose eq37 eq716 -- forward demodulation 716,37
  have eq1083 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ X2)))) = X0 := superpose eq167 eq37 -- superposition 37,167
  have eq1197 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ (((X0 ◇ X3) ◇ (X0 ◇ X3)) ◇ X2)))) = X0 := superpose eq1083 eq759 -- superposition 759,1083
  have eq1914 (X0 X1 : G) : ((X0 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X0 := superpose eq42 eq1197 -- superposition 1197,42
  have eq2275 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq1914 eq42 -- superposition 42,1914
  have eq2284 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ X0)) = (((X1 ◇ X1) ◇ ((X2 ◇ X0) ◇ X0)) ◇ (X1 ◇ X2)) := superpose eq1914 eq6 -- superposition 6,1914
  have eq2304 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X3) ◇ (X4 ◇ (X3 ◇ (X0 ◇ X1))))) = (((X2 ◇ X2) ◇ (X0 ◇ X4)) ◇ (X2 ◇ (X0 ◇ (X1 ◇ X0)))) := superpose eq1914 eq10 -- superposition 10,1914
  have eq2336 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = ((X0 ◇ X0) ◇ X0) := superpose eq2275 eq2275 -- superposition 2275,2275
  have eq2345 (X0 : G) : (X0 ◇ X0) = (X0 ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq2275 eq37 -- superposition 37,2275
  have eq2346 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X0)))) = X0 := superpose eq2275 eq10 -- superposition 10,2275
  have eq2350 (X0 X1 : G) : (X0 ◇ X1) = ((X0 ◇ X0) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ X0)) := superpose eq2275 eq42 -- superposition 42,2275
  have eq2360 (X0 X1 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = (((X1 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) := superpose eq2275 eq6 -- superposition 6,2275
  have eq2365 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X1)) = ((X1 ◇ X1) ◇ ((X0 ◇ X2) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X1)))) := superpose eq2275 eq35 -- superposition 35,2275
  have eq2386 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ X0)) = ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ X3) ◇ (X2 ◇ X0)))) := superpose eq2275 eq35 -- superposition 35,2275
  have eq2387 (X0 X1 X2 : G) : (X2 ◇ X2) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ (X1 ◇ (X0 ◇ X0))))) := superpose eq2275 eq42 -- superposition 42,2275
  have eq2424 (X0 X2 : G) : (X2 ◇ X2) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ (X0 ◇ X0)))) := superpose eq2304 eq2387 -- forward demodulation 2387,2304
  have eq2429 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X0 ◇ X1)) = ((X1 ◇ X1) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ X1)) := superpose eq2386 eq2365 -- forward demodulation 2365,2386
  have eq2431 (X0 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) = X0 := superpose eq2386 eq2346 -- forward demodulation 2346,2386
  have eq2439 (X0 X2 : G) : (X2 ◇ X2) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq2345 eq2424 -- forward demodulation 2424,2345
  have eq2441 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq2350 eq2429 -- forward demodulation 2429,2350
  have eq2443 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq2350 eq2431 -- forward demodulation 2431,2350
  have eq2449 (X0 X2 : G) : (X2 ◇ X2) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq2360 eq2439 -- forward demodulation 2439,2360
  have eq2450 (X0 X2 : G) : (X0 ◇ X0) = (X2 ◇ X2) := superpose eq2441 eq2449 -- forward demodulation 2449,2441
  have eq2729 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X3 ◇ X1)))) = (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) := superpose eq2443 eq10 -- superposition 10,2443
  have eq2807 (X0 X1 X2 : G) : (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) = ((X1 ◇ X1) ◇ ((X2 ◇ (X1 ◇ X1)) ◇ X1)) := superpose eq2386 eq2729 -- forward demodulation 2729,2386
  have eq2830 (X0 X1 X2 : G) : (X1 ◇ X2) = (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) := superpose eq2350 eq2807 -- forward demodulation 2807,2350
  have eq3230 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X4 ◇ X3) ◇ X3)) ◇ (X1 ◇ X4))) ◇ ((X2 ◇ X3) ◇ X3)) := superpose eq2450 eq36 -- superposition 36,2450
  have eq3232 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = (((X0 ◇ X0) ◇ (X3 ◇ X1)) ◇ ((X2 ◇ X3) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2)))) := superpose eq2450 eq167 -- superposition 167,2450
  have eq3245 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq2450 eq7 -- superposition 7,2450
  have eq3260 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq2450 eq2443 -- superposition 2443,2450
  have eq3292 (X0 X1 X2 : G) : (X1 ◇ X2) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2)))) := superpose eq2450 eq167 -- superposition 167,2450
  have eq3325 (X0 X1 X2 : G) : (X1 ◇ X2) = (((X0 ◇ X0) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2)))) := superpose eq2441 eq3292 -- forward demodulation 3292,2441
  have eq3335 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = (((X0 ◇ X0) ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3)) := superpose eq3260 eq3232 -- forward demodulation 3232,3260
  have eq3337 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = (((X0 ◇ X0) ◇ (X3 ◇ (X1 ◇ X3))) ◇ ((X2 ◇ X3) ◇ X3)) := superpose eq2284 eq3230 -- forward demodulation 3230,2284
  have eq3357 (X0 X1 X2 : G) : (X1 ◇ X2) = (((X0 ◇ X0) ◇ (X2 ◇ X1)) ◇ (X0 ◇ X0)) := superpose eq3260 eq3325 -- forward demodulation 3325,3260
  have eq3360 (X1 X2 X3 : G) : (X1 ◇ X2) = ((X1 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq3335 eq3337 -- forward demodulation 3337,3335
  have eq3365 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X1)) := superpose eq3260 eq3357 -- forward demodulation 3357,3260
  have eq3955 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ (X0 ◇ (X2 ◇ X3))) = ((X1 ◇ X3) ◇ X0) := superpose eq3260 eq759 -- superposition 759,3260
  have eq3971 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X0 ◇ (X3 ◇ ((X2 ◇ X2) ◇ X1)))) ◇ (X1 ◇ X0)) = X3 := superpose eq3260 eq6 -- superposition 6,3260
  have eq4027 (X1 X2 X3 : G) : ((X3 ◇ ((X2 ◇ X2) ◇ X1)) ◇ X1) = X3 := superpose eq2830 eq3971 -- forward demodulation 3971,2830
  have eq4150 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq2336 eq3245 -- superposition 3245,2336
  have eq4205 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ X4))) = (((X0 ◇ X0) ◇ X1) ◇ (X3 ◇ (X1 ◇ X4))) := superpose eq2336 eq759 -- superposition 759,2336
  have eq4235 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ X4))) = (((X0 ◇ X0) ◇ X4) ◇ X3) := superpose eq3955 eq4205 -- forward demodulation 4205,3955
  have eq4280 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq3360 eq4150 -- forward demodulation 4150,3360
  have eq4290 (X0 X1 X3 X4 : G) : (((X0 ◇ X0) ◇ X4) ◇ X3) = (((X1 ◇ X1) ◇ X4) ◇ X3) := superpose eq3955 eq4235 -- forward demodulation 4235,3955
  have eq8184 (X0 X1 X2 X3 : G) : ((X1 ◇ X3) ◇ X0) = (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X3))) := superpose eq4027 eq3360 -- superposition 3360,4027
  have eq12829 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq4290 eq4280 -- superposition 4280,4290
  have eq12900 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0)) := superpose eq8184 eq12829 -- forward demodulation 12829,8184
  have eq13135 (X0 X1 : G) : sK0 ≠ (sK0 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq3365 eq12900 -- forward demodulation 12900,3365
  have eq13291 (X1 : G) : sK0 ≠ (sK0 ◇ (X1 ◇ X1)) := superpose eq3365 eq13135 -- forward demodulation 13135,3365
  subsumption eq13291 eq3260

theorem Equation42323216_implies_Equation122355028 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation122355028 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation122355125_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation122355125 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ (X3 ◇ X4)))) ◇ (X4 ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (X0 ◇ (X6 ◇ ((X5 ◇ X3) ◇ X7)))) ◇ (X7 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ (X0 ◇ (X4 ◇ X5)))))) = X6 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X5) ◇ (X0 ◇ (X5 ◇ X6))))) ◇ (X7 ◇ X0))) ◇ ((X6 ◇ X4) ◇ X2)) = X7 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X4 ◇ X4) ◇ ((X5 ◇ X6) ◇ (X0 ◇ (X6 ◇ X3)))) = (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X0)) ◇ (X5 ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X4) ◇ (X5 ◇ (X4 ◇ ((X6 ◇ X6) ◇ ((X3 ◇ X7) ◇ (X0 ◇ (X7 ◇ X2)))))))) ◇ X0) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq39 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X4 ◇ X1)) ◇ (X2 ◇ X4)) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq44 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ (X4 ◇ X1)) ◇ (X2 ◇ X4)))) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq96 (X0 X1 X2 X3 X4 X5 : G) : (X5 ◇ X5) = (X0 ◇ (((X0 ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4)))) ◇ (X4 ◇ X1)) ◇ X3)) := superpose eq8 eq6 -- superposition 6,8
  have eq193 (X0 X1 X2 X3 X5 : G) : (X1 ◇ X5) = (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ ((X5 ◇ X0) ◇ (X3 ◇ X3))) := superpose eq6 eq9 -- superposition 9,6
  have eq265 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X5 ◇ X5) ◇ ((X6 ◇ (X4 ◇ X7)) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X4 ◇ X1)))) = ((X3 ◇ (X7 ◇ X2)) ◇ X6) := superpose eq10 eq44 -- superposition 44,10
  have eq266 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (X3 ◇ X4)) ◇ X0)) = (((X0 ◇ (X5 ◇ X3)) ◇ (X4 ◇ X5)) ◇ X2) := superpose eq44 eq44 -- superposition 44,44
  have eq270 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4) = (X0 ◇ (X4 ◇ (X2 ◇ X3))) := superpose eq44 eq39 -- superposition 39,44
  have eq272 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4)))) ◇ (X4 ◇ X1)) ◇ X3) = X0 := superpose eq44 eq8 -- superposition 8,44
  have eq311 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ (X3 ◇ X4)) ◇ X0)) = (X0 ◇ (X2 ◇ (X3 ◇ X4))) := superpose eq270 eq266 -- forward demodulation 266,270
  have eq377 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X9 ◇ X9) = (((X7 ◇ X7) ◇ (((X4 ◇ X8) ◇ (X6 ◇ (X8 ◇ X3))) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ (X2 ◇ (X3 ◇ X4))) ◇ (X5 ◇ X5))) ◇ (X6 ◇ X1)))) ◇ X2) := superpose eq10 eq11 -- superposition 11,10
  have eq410 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : ((((X1 ◇ X1) ◇ ((X2 ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X6) ◇ (X0 ◇ (X6 ◇ ((X7 ◇ X7) ◇ ((X5 ◇ X8) ◇ (X9 ◇ (X8 ◇ X4))))))))) ◇ X10)) ◇ (X9 ◇ X2)) ◇ X0) = X10 := superpose eq11 eq39 -- superposition 39,11
  have eq427 (X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (((X10 ◇ (X2 ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X6) ◇ (X0 ◇ (X6 ◇ ((X7 ◇ X7) ◇ ((X5 ◇ X8) ◇ (X9 ◇ (X8 ◇ X4)))))))))) ◇ (X9 ◇ X2)) ◇ X0) = X10 := superpose eq311 eq410 -- forward demodulation 410,311
  have eq440 (X2 X3 X4 X5 X8 X9 : G) : (X9 ◇ X9) = ((((X5 ◇ X5) ◇ ((X8 ◇ X3) ◇ (X2 ◇ (X3 ◇ X4)))) ◇ (X4 ◇ X8)) ◇ X2) := superpose eq265 eq377 -- forward demodulation 377,265
  have eq467 (X0 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X10 ◇ (X0 ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X6) ◇ (X0 ◇ (X6 ◇ ((X7 ◇ X7) ◇ ((X5 ◇ X8) ◇ (X9 ◇ (X8 ◇ X4)))))))) ◇ X9))) = X10 := superpose eq270 eq427 -- forward demodulation 427,270
  have eq470 (X5 X9 : G) : (X5 ◇ X5) = (X9 ◇ X9) := superpose eq272 eq440 -- forward demodulation 440,272
  have eq478 (X0 X10 : G) : (X10 ◇ (X0 ◇ X0)) = X10 := superpose eq11 eq467 -- forward demodulation 467,11
  have eq550 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq470 eq7 -- superposition 7,470
  have eq673 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X2) ◇ (X3 ◇ X3)) ◇ X4) = (((X5 ◇ X5) ◇ (X0 ◇ X1)) ◇ ((X4 ◇ ((X6 ◇ X6) ◇ (X2 ◇ X0))) ◇ (X7 ◇ X7))) := superpose eq193 eq193 -- superposition 193,193
  have eq690 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ ((X4 ◇ X4) ◇ ((X5 ◇ X6) ◇ (X7 ◇ (X6 ◇ X8))))) ◇ (X0 ◇ X7)))) = (((X9 ◇ X9) ◇ (((X8 ◇ X5) ◇ X3) ◇ X1)) ◇ (X0 ◇ (X10 ◇ X10))) := superpose eq9 eq193 -- superposition 193,9
  have eq691 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X2 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X0))) = (((X5 ◇ X5) ◇ (((X1 ◇ X4) ◇ (X6 ◇ X6)) ◇ X2)) ◇ ((X0 ◇ X1) ◇ (X7 ◇ X7))) := superpose eq193 eq193 -- superposition 193,193
  have eq706 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X1 ◇ (X2 ◇ X2)) = (((X3 ◇ X3) ◇ ((((X4 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X7) ◇ (X8 ◇ (X7 ◇ X4))))) ◇ (X0 ◇ X8)) ◇ X1)) ◇ X0) := superpose eq9 eq193 -- superposition 193,9
  have eq710 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = (((X3 ◇ X3) ◇ (X2 ◇ X1)) ◇ (X0 ◇ X0)) := superpose eq470 eq193 -- superposition 193,470
  have eq733 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq193 eq6 -- superposition 6,193
  have eq734 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ ((X3 ◇ X3) ◇ ((X2 ◇ X4) ◇ (X5 ◇ (X4 ◇ X1))))) = ((X0 ◇ (X1 ◇ X2)) ◇ X5) := superpose eq193 eq11 -- superposition 11,193
  have eq837 (X1 X2 X3 : G) : (X1 ◇ X2) = ((X3 ◇ X3) ◇ (X2 ◇ X1)) := superpose eq478 eq710 -- forward demodulation 710,478
  have eq840 (X0 X1 X2 X4 X5 X6 X7 X8 : G) : (X1 ◇ (X2 ◇ X2)) = ((X1 ◇ (((X4 ◇ X5) ◇ ((X6 ◇ X6) ◇ ((X5 ◇ X7) ◇ (X8 ◇ (X7 ◇ X4))))) ◇ (X0 ◇ X8))) ◇ X0) := superpose eq311 eq706 -- forward demodulation 706,311
  have eq851 (X0 X1 X2 X3 X4 X5 X6 : G) : (X2 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X0))) = (((X5 ◇ X5) ◇ (((X1 ◇ X4) ◇ (X6 ◇ X6)) ◇ X2)) ◇ (X0 ◇ X1)) := superpose eq478 eq691 -- forward demodulation 691,478
  have eq852 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ ((X4 ◇ X4) ◇ ((X5 ◇ X6) ◇ (X7 ◇ (X6 ◇ X8))))) ◇ (X0 ◇ X7)))) = (((X9 ◇ X9) ◇ (((X8 ◇ X5) ◇ X3) ◇ X1)) ◇ X0) := superpose eq478 eq690 -- forward demodulation 690,478
  have eq869 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X2) ◇ (X3 ◇ X3)) ◇ X4) = (((X5 ◇ X5) ◇ (X0 ◇ X1)) ◇ (X4 ◇ ((X6 ◇ X6) ◇ (X2 ◇ X0)))) := superpose eq478 eq673 -- forward demodulation 673,478
  have eq901 (X0 X1 X2 X4 X5 X8 : G) : (X1 ◇ (X2 ◇ X2)) = ((X1 ◇ ((((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ X8) ◇ (X0 ◇ X8))) ◇ X0) := superpose eq734 eq840 -- forward demodulation 840,734
  have eq911 (X0 X1 X2 X3 X4 X6 : G) : (X2 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X0))) = ((X2 ◇ ((X1 ◇ X4) ◇ (X6 ◇ X6))) ◇ (X0 ◇ X1)) := superpose eq311 eq851 -- forward demodulation 851,311
  have eq912 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (X1 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ ((X4 ◇ X4) ◇ ((X5 ◇ X6) ◇ (X7 ◇ (X6 ◇ X8))))) ◇ (X0 ◇ X7)))) = ((X1 ◇ ((X8 ◇ X5) ◇ X3)) ◇ X0) := superpose eq837 eq852 -- forward demodulation 852,837
  have eq923 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X2) ◇ (X3 ◇ X3)) ◇ X4) = (((X5 ◇ X5) ◇ (X0 ◇ X1)) ◇ (X4 ◇ (X0 ◇ X2))) := superpose eq837 eq869 -- forward demodulation 869,837
  have eq948 (X0 X1 X2 X4 X5 : G) : (X1 ◇ (X2 ◇ X2)) = ((X1 ◇ (((X4 ◇ X5) ◇ (X4 ◇ X5)) ◇ X0)) ◇ X0) := superpose eq733 eq901 -- forward demodulation 901,733
  have eq955 (X0 X1 X2 X3 X4 : G) : (X2 ◇ ((X3 ◇ X3) ◇ (X4 ◇ X0))) = ((X2 ◇ (X1 ◇ X4)) ◇ (X0 ◇ X1)) := superpose eq478 eq911 -- forward demodulation 911,478
  have eq956 (X0 X1 X3 X4 X5 X6 X7 X8 : G) : ((X1 ◇ ((X8 ◇ X5) ◇ X3)) ◇ X0) = (X1 ◇ ((X0 ◇ X7) ◇ (X3 ◇ ((X4 ◇ X4) ◇ ((X5 ◇ X6) ◇ (X7 ◇ (X6 ◇ X8))))))) := superpose eq311 eq912 -- forward demodulation 912,311
  have eq962 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ (X3 ◇ X3)) ◇ X4) = ((X1 ◇ X0) ◇ (X4 ◇ (X0 ◇ X2))) := superpose eq837 eq923 -- forward demodulation 923,837
  have eq983 (X0 X1 X2 X4 : G) : (X1 ◇ (X2 ◇ X2)) = ((X1 ◇ ((X4 ◇ X4) ◇ X0)) ◇ X0) := superpose eq733 eq948 -- forward demodulation 948,733
  have eq985 (X0 X1 X2 X4 : G) : ((X2 ◇ (X1 ◇ X4)) ◇ (X0 ◇ X1)) = (X2 ◇ (X0 ◇ X4)) := superpose eq837 eq955 -- forward demodulation 955,837
  have eq986 (X0 X1 X3 X5 X7 X8 : G) : ((X1 ◇ ((X8 ◇ X5) ◇ X3)) ◇ X0) = (X1 ◇ ((X0 ◇ X7) ◇ ((X3 ◇ (X8 ◇ X5)) ◇ X7))) := superpose eq734 eq956 -- forward demodulation 956,734
  have eq991 (X0 X1 X2 X4 : G) : ((X1 ◇ X2) ◇ X4) = ((X1 ◇ X0) ◇ (X4 ◇ (X0 ◇ X2))) := superpose eq478 eq962 -- forward demodulation 962,478
  have eq1001 (X0 X1 X4 : G) : ((X1 ◇ ((X4 ◇ X4) ◇ X0)) ◇ X0) = X1 := superpose eq478 eq983 -- forward demodulation 983,478
  have eq1003 (X0 X1 X3 X5 X8 : G) : ((X1 ◇ ((X8 ◇ X5) ◇ X3)) ◇ X0) = (X1 ◇ (X0 ◇ (X3 ◇ (X8 ◇ X5)))) := superpose eq733 eq986 -- forward demodulation 986,733
  have eq1994 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X5 ◇ X6) = (((X0 ◇ (((X0 ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4)))) ◇ (X4 ◇ X1)) ◇ X3)) ◇ (X7 ◇ X5)) ◇ (X6 ◇ X7)) := superpose eq96 eq39 -- superposition 39,96
  have eq2020 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ (((X0 ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4)))) ◇ (X4 ◇ X1)) ◇ X3)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ (((X0 ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4)))) ◇ (X4 ◇ X1)) ◇ X3)) ◇ sK1) ◇ sK2))) := superpose eq96 eq550 -- superposition 550,96
  have eq2228 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (((X0 ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4)))) ◇ (X4 ◇ X1)) ◇ X3)) ◇ sK0) ◇ ((X0 ◇ (((X0 ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4)))) ◇ (X4 ◇ X1)) ◇ X3)) ◇ sK1))) := superpose eq733 eq2020 -- forward demodulation 2020,733
  have eq2252 (X0 X1 X2 X3 X4 X5 X6 : G) : (X5 ◇ X6) = ((X0 ◇ (((X0 ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4)))) ◇ (X4 ◇ X1)) ◇ X3)) ◇ (X6 ◇ X5)) := superpose eq985 eq1994 -- forward demodulation 1994,985
  have eq2451 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (((X0 ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4)))) ◇ (X4 ◇ X1)) ◇ X3)) ◇ sK0) ◇ (X0 ◇ (sK1 ◇ (X3 ◇ ((X0 ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4)))) ◇ (X4 ◇ X1))))))) := superpose eq1003 eq2228 -- forward demodulation 2228,1003
  have eq2473 (X0 X1 X2 X3 X4 X5 X6 : G) : (X5 ◇ X6) = (X0 ◇ ((X6 ◇ X5) ◇ (X3 ◇ ((X0 ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4)))) ◇ (X4 ◇ X1))))) := superpose eq1003 eq2252 -- forward demodulation 2252,1003
  have eq2658 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ ((X0 ◇ ((X4 ◇ X1) ◇ ((X3 ◇ (X2 ◇ X4)) ◇ (X1 ◇ X2)))) ◇ X3)) ◇ sK0) ◇ (X0 ◇ (sK1 ◇ (X3 ◇ (X0 ◇ ((X4 ◇ X1) ◇ ((X3 ◇ (X2 ◇ X4)) ◇ (X1 ◇ X2))))))))) := superpose eq1003 eq2451 -- forward demodulation 2451,1003
  have eq2678 (X0 X1 X2 X3 X4 X5 X6 : G) : (X5 ◇ X6) = (X0 ◇ ((X6 ◇ X5) ◇ (X3 ◇ (X0 ◇ ((X4 ◇ X1) ◇ ((X3 ◇ (X2 ◇ X4)) ◇ (X1 ◇ X2))))))) := superpose eq1003 eq2473 -- forward demodulation 2473,1003
  have eq2853 (X0 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ ((X0 ◇ ((X4 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4)))) ◇ X3)) ◇ sK0) ◇ (X0 ◇ (sK1 ◇ (X3 ◇ (X0 ◇ ((X4 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4))))))))) := superpose eq991 eq2658 -- forward demodulation 2658,991
  have eq2872 (X0 X2 X3 X4 X5 X6 : G) : (X5 ◇ X6) = (X0 ◇ ((X6 ◇ X5) ◇ (X3 ◇ (X0 ◇ ((X4 ◇ X2) ◇ (X3 ◇ (X2 ◇ X4))))))) := superpose eq991 eq2678 -- forward demodulation 2678,991
  have eq3027 (X0 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ ((X0 ◇ ((X4 ◇ X4) ◇ X3)) ◇ X3)) ◇ sK0) ◇ (X0 ◇ (sK1 ◇ (X3 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X3))))))) := superpose eq991 eq2853 -- forward demodulation 2853,991
  have eq3046 (X0 X3 X4 X5 X6 : G) : (X5 ◇ X6) = (X0 ◇ ((X6 ◇ X5) ◇ (X3 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X3))))) := superpose eq991 eq2872 -- forward demodulation 2872,991
  have eq3173 (X0 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ (sK0 ◇ (X3 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X3))))) ◇ (X0 ◇ (sK1 ◇ (X3 ◇ (X0 ◇ ((X4 ◇ X4) ◇ X3))))))) := superpose eq1003 eq3027 -- forward demodulation 3027,1003
  have eq3501 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ (sK0 ◇ ((X1 ◇ X1) ◇ X0))) ◇ (X0 ◇ (sK1 ◇ ((X1 ◇ X1) ◇ X0))))) := superpose eq478 eq3173 -- superposition 3173,478
  have eq3520 (X0 X1 : G) : sK0 ≠ ((sK0 ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0) := superpose eq3046 eq3501 -- forward demodulation 3501,3046
  subsumption eq3520 eq1001

theorem Equation42323216_implies_Equation122355125 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation122355125 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation122696042_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation122696042 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X2) ◇ X3) ◇ (X0 ◇ X3))) ◇ (X2 ◇ X1)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X4 ◇ (X2 ◇ X1)))) ◇ ((((X1 ◇ X2) ◇ X3) ◇ (X0 ◇ X3)) ◇ (X1 ◇ X1))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((X4 ◇ X4) ◇ (((X4 ◇ X3) ◇ X5) ◇ (X0 ◇ X5))) = (((X1 ◇ X1) ◇ (((X1 ◇ X2) ◇ (X3 ◇ X4)) ◇ X0)) ◇ (X2 ◇ X1)) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ ((((X1 ◇ X2) ◇ ((X2 ◇ X2) ◇ (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3)))) ◇ X4) ◇ (X5 ◇ X4))) ◇ X0) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq41 (X0 X1 X2 X3 X4 X6 X7 : G) : (((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X3)) ◇ X4)) ◇ (X1 ◇ X0)) = (((X6 ◇ X6) ◇ (((X6 ◇ X7) ◇ (X2 ◇ X3)) ◇ X4)) ◇ (X7 ◇ X6)) := superpose eq10 eq10 -- superposition 10,10
  have eq64 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ X2) ◇ (X3 ◇ X2))) = ((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ X4) ◇ (X3 ◇ X4))) := superpose eq10 eq10 -- superposition 10,10
  have eq79 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ X2) ◇ ((X3 ◇ (X1 ◇ X0)) ◇ X2))) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq110 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X2) = ((((X0 ◇ (X1 ◇ X2)) ◇ X3) ◇ ((X0 ◇ (X1 ◇ X2)) ◇ X3)) ◇ (((((X0 ◇ (X1 ◇ X2)) ◇ X3) ◇ ((X2 ◇ X1) ◇ X3)) ◇ X4) ◇ (X0 ◇ X4))) := superpose eq79 eq79 -- superposition 79,79
  have eq119 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ (X1 ◇ X2)) ◇ X3) ◇ ((X0 ◇ (X1 ◇ X2)) ◇ X3)) ◇ (((((X0 ◇ (X1 ◇ X2)) ◇ X3) ◇ ((X2 ◇ X1) ◇ X3)) ◇ X4) ◇ (X5 ◇ X4))) = (((X2 ◇ X2) ◇ (X0 ◇ X5)) ◇ (X2 ◇ X2)) := superpose eq79 eq10 -- superposition 10,79
  have eq138 (X0 X2 : G) : (X2 ◇ X2) = (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X2)) := superpose eq119 eq110 -- forward demodulation 110,119
  have eq174 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X2 ◇ X3) ◇ X4) ◇ (X5 ◇ X4))) ◇ (X3 ◇ X2))) ◇ X6)) ◇ (X1 ◇ X0)) ◇ X5) = X6 := superpose eq10 eq11 -- superposition 11,10
  have eq200 (X0 X1 X5 X6 : G) : ((((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ X5) ◇ X6)) ◇ (X1 ◇ X0)) ◇ X5) = X6 := superpose eq6 eq174 -- forward demodulation 174,6
  have eq209 (X0 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq138 eq6 -- superposition 6,138
  have eq240 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq138 eq209 -- forward demodulation 209,138
  have eq365 (X0 X1 : G) : (X0 ◇ X1) = (((X0 ◇ X0) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X1 ◇ X0)) := superpose eq240 eq6 -- superposition 6,240
  have eq444 (X0 X1 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) := superpose eq138 eq200 -- superposition 200,138
  have eq516 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq138 eq444 -- forward demodulation 444,138
  have eq538 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X0) ◇ X2) ◇ (X3 ◇ X2)))) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ X3) := superpose eq516 eq11 -- superposition 11,516
  have eq547 (X0 X1 X2 : G) : (X2 ◇ X2) = ((((X0 ◇ X0) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) := superpose eq516 eq200 -- superposition 200,516
  have eq562 (X0 X1 : G) : (X0 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X0)) := superpose eq516 eq6 -- superposition 6,516
  have eq564 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ X2) = (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ X2) := superpose eq516 eq200 -- superposition 200,516
  have eq631 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X0 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq365 eq547 -- forward demodulation 547,365
  have eq828 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X1) ◇ (X2 ◇ (X1 ◇ X0)))) = X2 := superpose eq562 eq79 -- superposition 79,562
  have eq1030 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X1) ◇ X2)) = ((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ X3) ◇ (X2 ◇ X3))) := superpose eq562 eq64 -- superposition 64,562
  have eq1494 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X3) ◇ X4) ◇ ((X5 ◇ (X3 ◇ X2)) ◇ X4))) = X5 := superpose eq631 eq79 -- superposition 79,631
  have eq1501 (X0 X1 X2 X3 : G) : (X2 ◇ X3) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X3 ◇ X2)) := superpose eq631 eq562 -- superposition 562,631
  have eq1517 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ (((X5 ◇ X6) ◇ (X3 ◇ X2)) ◇ X4)) ◇ (X6 ◇ X5)) = ((X2 ◇ X2) ◇ (((X2 ◇ X3) ◇ X4) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) := superpose eq631 eq10 -- superposition 10,631
  have eq1524 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (((X2 ◇ X3) ◇ X4) ◇ (X5 ◇ X4))) = ((X2 ◇ X2) ◇ (((X2 ◇ X3) ◇ X5) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) := superpose eq631 eq64 -- superposition 64,631
  have eq1538 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X1)))) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) = X3 := superpose eq631 eq9 -- superposition 9,631
  have eq1567 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq631 eq562 -- superposition 562,631
  have eq1568 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X1))) ◇ (X0 ◇ X0))) = X3 := superpose eq631 eq79 -- superposition 79,631
  have eq1587 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ X3) = ((X0 ◇ X0) ◇ (X3 ◇ (X1 ◇ X2))) := superpose eq631 eq562 -- superposition 562,631
  have eq1635 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X1)))) = X3 := superpose eq1587 eq1568 -- forward demodulation 1568,1587
  have eq1659 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X1)))) ◇ (X0 ◇ X0)) = X3 := superpose eq516 eq1538 -- forward demodulation 1538,516
  have eq1664 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (((X2 ◇ X3) ◇ X4) ◇ (X5 ◇ X4))) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X3) ◇ X5)) := superpose eq1587 eq1524 -- forward demodulation 1524,1587
  have eq1668 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ (((X5 ◇ X6) ◇ (X3 ◇ X2)) ◇ X4)) ◇ (X6 ◇ X5)) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X2 ◇ X3) ◇ X4)) := superpose eq1587 eq1517 -- forward demodulation 1517,1587
  have eq1675 (X2 X3 X4 X5 : G) : (((X5 ◇ (X3 ◇ X2)) ◇ X4) ◇ ((X2 ◇ X3) ◇ X4)) = X5 := superpose eq1501 eq1494 -- forward demodulation 1494,1501
  have eq1722 (X1 X2 X3 : G) : ((X3 ◇ (X2 ◇ X1)) ◇ (X1 ◇ X2)) = X3 := superpose eq1587 eq1635 -- forward demodulation 1635,1587
  have eq1736 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X1 ◇ X2) ◇ (X3 ◇ (X2 ◇ X1)))) ◇ (X0 ◇ X0)) = X3 := superpose eq564 eq1659 -- forward demodulation 1659,564
  have eq1740 (X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (((X2 ◇ X3) ◇ X4) ◇ (X5 ◇ X4))) = (X5 ◇ (X2 ◇ X3)) := superpose eq1501 eq1664 -- forward demodulation 1664,1501
  have eq1744 (X2 X3 X4 X5 X6 : G) : (X4 ◇ (X2 ◇ X3)) = (((X5 ◇ X5) ◇ (((X5 ◇ X6) ◇ (X3 ◇ X2)) ◇ X4)) ◇ (X6 ◇ X5)) := superpose eq1501 eq1668 -- forward demodulation 1668,1501
  have eq1782 (X0 X3 : G) : (X3 ◇ (X0 ◇ X0)) = X3 := superpose eq828 eq1736 -- forward demodulation 1736,828
  have eq1784 (X2 X3 X4 X5 : G) : (X5 ◇ (X2 ◇ X3)) = ((X5 ◇ X4) ◇ ((X2 ◇ X3) ◇ X4)) := superpose eq1587 eq1740 -- forward demodulation 1740,1587
  have eq1827 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X5)) ◇ ((X2 ◇ (X0 ◇ (X3 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) = (((X6 ◇ X6) ◇ (((X6 ◇ X7) ◇ ((((X1 ◇ X3) ◇ X4) ◇ (X2 ◇ X4)) ◇ (X1 ◇ X1))) ◇ X5)) ◇ (X7 ◇ X6)) := superpose eq9 eq41 -- superposition 41,9
  have eq1943 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X2) ◇ (((X3 ◇ X4) ◇ X5) ◇ ((X0 ◇ (X4 ◇ X3)) ◇ X5))) ◇ X6)) ◇ (X2 ◇ X1)) = (((X3 ◇ X3) ◇ (X0 ◇ X6)) ◇ (X3 ◇ X3)) := superpose eq79 eq41 -- superposition 41,79
  have eq1967 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X2) ◇ ((((X3 ◇ X4) ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X3) ◇ X5) ◇ (X6 ◇ X5)))) ◇ X7) ◇ (X0 ◇ X7))) ◇ X6)) ◇ (X2 ◇ X1)) = ((((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ X0) ◇ ((X3 ◇ X4) ◇ (X3 ◇ X4))) := superpose eq11 eq41 -- superposition 41,11
  have eq2069 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ ((((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X3)) ◇ X4)) ◇ (X1 ◇ X0)) ◇ (X7 ◇ (X6 ◇ X5)))) = (((X8 ◇ X8) ◇ (((X8 ◇ X9) ◇ ((((X5 ◇ X6) ◇ (X2 ◇ X3)) ◇ X4) ◇ (X5 ◇ X5))) ◇ X7)) ◇ (X9 ◇ X8)) := superpose eq41 eq10 -- superposition 10,41
  have eq2144 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X5 ◇ X5) ◇ (X5 ◇ X5)) ◇ ((((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X3)) ◇ X4)) ◇ (X1 ◇ X0)) ◇ (X7 ◇ (X6 ◇ X5)))) = (X7 ◇ ((X5 ◇ X5) ◇ (((X5 ◇ X6) ◇ (X2 ◇ X3)) ◇ X4))) := superpose eq1744 eq2069 -- forward demodulation 2069,1744
  have eq2220 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X2) ◇ ((((X3 ◇ X4) ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X3) ◇ X5) ◇ (X6 ◇ X5)))) ◇ X7) ◇ (X0 ◇ X7))) ◇ X6)) ◇ (X2 ◇ X1)) = (((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ X0) := superpose eq1782 eq1967 -- forward demodulation 1967,1782
  have eq2244 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X2) ◇ (((X3 ◇ X4) ◇ X5) ◇ ((X0 ◇ (X4 ◇ X3)) ◇ X5))) ◇ X6)) ◇ (X2 ◇ X1)) = ((X3 ◇ X3) ◇ (X0 ◇ X6)) := superpose eq1782 eq1943 -- forward demodulation 1943,1782
  have eq2327 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X5)) ◇ ((X2 ◇ (X0 ◇ (X3 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) = (X5 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X3) ◇ X4) ◇ (X2 ◇ X4)))) := superpose eq1744 eq1827 -- forward demodulation 1827,1744
  have eq2386 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X7 ◇ ((X5 ◇ X5) ◇ (((X5 ◇ X6) ◇ (X2 ◇ X3)) ◇ X4))) = ((X5 ◇ X5) ◇ ((((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X3)) ◇ X4)) ◇ (X1 ◇ X0)) ◇ (X7 ◇ (X6 ◇ X5)))) := superpose eq564 eq2144 -- forward demodulation 2144,564
  have eq2455 (X0 X3 X4 X5 X6 X7 : G) : (((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ X0) = (X6 ◇ ((X0 ◇ X7) ◇ (((X3 ◇ X4) ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X3) ◇ X5) ◇ (X6 ◇ X5)))) ◇ X7))) := superpose eq1744 eq2220 -- forward demodulation 2220,1744
  have eq2472 (X0 X3 X4 X5 X6 : G) : ((X3 ◇ X3) ◇ (X0 ◇ X6)) = (X6 ◇ (((X0 ◇ (X4 ◇ X3)) ◇ X5) ◇ ((X3 ◇ X4) ◇ X5))) := superpose eq1744 eq2244 -- forward demodulation 2244,1744
  have eq2543 (X0 X1 X2 X3 X5 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X5)) ◇ ((X2 ◇ (X0 ◇ (X3 ◇ X1))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) = (X5 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X3) ◇ X2))) := superpose eq1030 eq2327 -- forward demodulation 2327,1030
  have eq2594 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X7 ◇ ((X5 ◇ X5) ◇ (((X5 ◇ X6) ◇ (X2 ◇ X3)) ◇ X4))) = ((X7 ◇ (X6 ◇ X5)) ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X3)) ◇ X4)) ◇ (X1 ◇ X0))) := superpose eq1587 eq2386 -- forward demodulation 2386,1587
  have eq2651 (X0 X3 X4 X5 X6 : G) : (((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ X0) = (X6 ◇ (X0 ◇ ((X3 ◇ X4) ◇ ((X4 ◇ X4) ◇ (((X4 ◇ X3) ◇ X5) ◇ (X6 ◇ X5)))))) := superpose eq1784 eq2455 -- forward demodulation 2455,1784
  have eq2662 (X0 X3 X6 : G) : (X6 ◇ X0) = ((X3 ◇ X3) ◇ (X0 ◇ X6)) := superpose eq1675 eq2472 -- forward demodulation 2472,1675
  have eq2718 (X0 X1 X2 X3 X5 : G) : (X5 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X3) ◇ X2))) = (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ (X0 ◇ X5)) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X1)))) := superpose eq1782 eq2543 -- forward demodulation 2543,1782
  have eq2760 (X2 X3 X4 X5 X6 X7 : G) : (X7 ◇ ((X5 ◇ X5) ◇ (((X5 ◇ X6) ◇ (X2 ◇ X3)) ◇ X4))) = ((X7 ◇ (X6 ◇ X5)) ◇ (X4 ◇ (X3 ◇ X2))) := superpose eq1744 eq2594 -- forward demodulation 2594,1744
  have eq2802 (X0 X3 X4 X6 : G) : (((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ X0) = (X6 ◇ (X0 ◇ (((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ X6))) := superpose eq538 eq2651 -- forward demodulation 2651,538
  have eq2841 (X0 X1 X2 X3 X5 : G) : (X5 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X3) ◇ X2))) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X5)) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X1)))) := superpose eq564 eq2718 -- forward demodulation 2718,564
  have eq2874 (X2 X3 X4 X5 X6 X7 : G) : ((X7 ◇ (X6 ◇ X5)) ◇ (X4 ◇ (X3 ◇ X2))) = (X7 ◇ (X4 ◇ ((X5 ◇ X6) ◇ (X2 ◇ X3)))) := superpose eq2662 eq2760 -- forward demodulation 2760,2662
  have eq2930 (X0 X1 X2 X3 X5 : G) : (X5 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X3) ◇ X2))) = (((X1 ◇ X1) ◇ (X0 ◇ X5)) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X1)))) := superpose eq564 eq2841 -- forward demodulation 2841,564
  have eq2980 (X0 X1 X2 X3 X5 : G) : (X5 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X3) ◇ X2))) = ((X1 ◇ X1) ◇ (X2 ◇ ((X5 ◇ X0) ◇ ((X3 ◇ X1) ◇ X0)))) := superpose eq2874 eq2930 -- forward demodulation 2930,2874
  have eq3013 (X0 X1 X2 X3 X5 : G) : (X5 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X3) ◇ X2))) = (((X5 ◇ X0) ◇ ((X3 ◇ X1) ◇ X0)) ◇ X2) := superpose eq1587 eq2980 -- forward demodulation 2980,1587
  have eq3033 (X1 X2 X3 X5 : G) : (X5 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X3) ◇ X2))) = ((X5 ◇ (X3 ◇ X1)) ◇ X2) := superpose eq1784 eq3013 -- forward demodulation 3013,1784
  have eq3049 (X1 X2 X3 X5 : G) : ((X5 ◇ (X3 ◇ X1)) ◇ X2) = (X5 ◇ (X2 ◇ (X1 ◇ X3))) := superpose eq2662 eq3033 -- forward demodulation 3033,2662
  have eq3141 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1567 eq7 -- superposition 7,1567
  have eq3171 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq1784 eq3141 -- forward demodulation 3141,1784
  have eq5439 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X1) ◇ (sK0 ◇ (X1 ◇ X0))) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ sK1))) := superpose eq3049 eq3171 -- superposition 3171,3049
  have eq5493 (X0 X1 : G) : sK0 ≠ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (sK0 ◇ (X1 ◇ X0)))) := superpose eq2802 eq5439 -- forward demodulation 5439,2802
  have eq5568 (X0 X1 : G) : sK0 ≠ ((sK0 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) := superpose eq1501 eq5493 -- forward demodulation 5493,1501
  subsumption eq5568 eq1722

theorem Equation42323216_implies_Equation122696042 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation122696042 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation122699868_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation122699868 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3))) ◇ (X1 ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ ((X0 ◇ X4) ◇ (X5 ◇ X4))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3))))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X2) ◇ X3) ◇ (X0 ◇ X3)) ◇ (((X1 ◇ X2) ◇ X3) ◇ (X0 ◇ X3))) ◇ (X0 ◇ (X4 ◇ (X2 ◇ X1)))) ◇ ((((X1 ◇ X2) ◇ X3) ◇ (X0 ◇ X3)) ◇ (X2 ◇ X2))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X3) ◇ X5) ◇ (X0 ◇ X5))) = (((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ (X3 ◇ X4)) ◇ X0)) ◇ (X1 ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3))) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3)))) ◇ ((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3)))) ◇ X4) ◇ (X5 ◇ X4))) ◇ X0) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq39 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X0) ◇ X2) ◇ (X3 ◇ X2))) = ((X0 ◇ X0) ◇ (((X1 ◇ X0) ◇ X4) ◇ (X3 ◇ X4))) := superpose eq10 eq10 -- superposition 10,10
  have eq47 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X0) ◇ X2) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ X2))) = X3 := superpose eq10 eq6 -- superposition 6,10
  have eq111 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X4 ◇ X4) ◇ (((X5 ◇ X4) ◇ (X0 ◇ X1)) ◇ X3)) = ((X4 ◇ X4) ◇ (((X5 ◇ X4) ◇ X6) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X0) ◇ X2) ◇ (X3 ◇ X2))) ◇ X6))) := superpose eq10 eq47 -- superposition 47,10
  have eq114 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X2) = ((((X1 ◇ X2) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (((((X0 ◇ (X2 ◇ X1)) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3)) ◇ X4) ◇ (X0 ◇ X4))) := superpose eq47 eq47 -- superposition 47,47
  have eq123 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X2) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (((((X0 ◇ (X2 ◇ X1)) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3)) ◇ X4) ◇ (X5 ◇ X4))) = (((X2 ◇ X2) ◇ (X0 ◇ X5)) ◇ (X2 ◇ X2)) := superpose eq47 eq10 -- superposition 10,47
  have eq143 (X0 X2 : G) : (X2 ◇ X2) = (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X2)) := superpose eq123 eq114 -- forward demodulation 114,123
  have eq215 (X0 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq143 eq6 -- superposition 6,143
  have eq247 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq143 eq215 -- forward demodulation 215,143
  have eq294 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X0 ◇ X0) ◇ (((X1 ◇ X0) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X2) ◇ X4) ◇ (X5 ◇ X4))) ◇ (X2 ◇ X3))) ◇ X6)) ◇ (X0 ◇ X1)) ◇ X5) = X6 := superpose eq10 eq11 -- superposition 11,10
  have eq311 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X0 ◇ (X8 ◇ X6))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X9) ◇ (((((X3 ◇ X3) ◇ (((X4 ◇ X3) ◇ X5) ◇ (X6 ◇ X5))) ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X3) ◇ X5) ◇ (X6 ◇ X5)))) ◇ ((((X3 ◇ X4) ◇ ((X3 ◇ X3) ◇ (((X4 ◇ X3) ◇ X5) ◇ (X6 ◇ X5)))) ◇ X7) ◇ (X0 ◇ X7))) ◇ X9))))) = X8 := superpose eq11 eq8 -- superposition 8,11
  have eq325 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X0 ◇ (X8 ◇ X6))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X3) ◇ X5) ◇ (X6 ◇ X5))) ◇ (X3 ◇ X4))) ◇ X0)))) = X8 := superpose eq111 eq311 -- forward demodulation 311,111
  have eq326 (X0 X1 X5 X6 : G) : ((((X0 ◇ X0) ◇ (((X1 ◇ X0) ◇ X5) ◇ X6)) ◇ (X0 ◇ X1)) ◇ X5) = X6 := superpose eq6 eq294 -- forward demodulation 294,6
  have eq332 (X0 X1 X2 X6 X8 : G) : ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X0 ◇ (X8 ◇ X6))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X6) ◇ X0)))) = X8 := superpose eq6 eq325 -- forward demodulation 325,6
  have eq343 (X0 X1 : G) : (X0 ◇ X1) = (((X1 ◇ X1) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X1 ◇ X0)) := superpose eq247 eq6 -- superposition 6,247
  have eq418 (X0 X1 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) := superpose eq143 eq326 -- superposition 326,143
  have eq477 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq143 eq418 -- forward demodulation 418,143
  have eq502 (X0 X1 X2 : G) : (X2 ◇ X2) = ((((X1 ◇ X1) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) := superpose eq477 eq326 -- superposition 326,477
  have eq517 (X0 X1 : G) : (X1 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X1)) := superpose eq477 eq6 -- superposition 6,477
  have eq518 (X0 X1 X2 : G) : ((X1 ◇ X0) ◇ X2) = (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ X2) := superpose eq477 eq326 -- superposition 326,477
  have eq581 (X0 X1 X2 : G) : (X2 ◇ X2) = ((X0 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq343 eq502 -- forward demodulation 502,343
  have eq737 (X0 X1 X2 X3 : G) : ((((X1 ◇ X2) ◇ X3) ◇ ((X0 ◇ (X2 ◇ X1)) ◇ X3)) ◇ (X2 ◇ X2)) = (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0) := superpose eq47 eq517 -- superposition 517,47
  have eq826 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ X0) = ((((X1 ◇ X2) ◇ X3) ◇ ((X0 ◇ (X2 ◇ X1)) ◇ X3)) ◇ (X2 ◇ X2)) := superpose eq518 eq737 -- forward demodulation 737,518
  have eq1220 (X0 X1 X2 X3 : G) : (X2 ◇ X3) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X3 ◇ X2)) := superpose eq581 eq517 -- superposition 517,581
  have eq1236 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ (((X6 ◇ X5) ◇ (X2 ◇ X3)) ◇ X4)) ◇ (X5 ◇ X6)) = ((X2 ◇ X2) ◇ (((X3 ◇ X2) ◇ X4) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) := superpose eq581 eq10 -- superposition 10,581
  have eq1243 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (((X3 ◇ X2) ◇ X4) ◇ (X5 ◇ X4))) = ((X2 ◇ X2) ◇ (((X3 ◇ X2) ◇ X5) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) := superpose eq581 eq39 -- superposition 39,581
  have eq1286 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq581 eq517 -- superposition 517,581
  have eq1290 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X2) ◇ X3) ◇ ((X4 ◇ (X2 ◇ X1)) ◇ X3)) ◇ (((X1 ◇ X2) ◇ X3) ◇ ((X4 ◇ (X2 ◇ X1)) ◇ X3))) ◇ (X0 ◇ X0)) ◇ ((((X1 ◇ X2) ◇ X3) ◇ ((X4 ◇ (X2 ◇ X1)) ◇ X3)) ◇ (X2 ◇ X2))) = X4 := superpose eq581 eq9 -- superposition 9,581
  have eq1306 (X0 X1 X2 X3 : G) : (X1 ◇ (X2 ◇ X3)) = ((X0 ◇ X0) ◇ ((X2 ◇ X3) ◇ X1)) := superpose eq581 eq517 -- superposition 517,581
  have eq1346 (X0 X1 X2 X3 X4 : G) : ((((((X1 ◇ X2) ◇ X3) ◇ ((X4 ◇ (X2 ◇ X1)) ◇ X3)) ◇ (((X1 ◇ X2) ◇ X3) ◇ ((X4 ◇ (X2 ◇ X1)) ◇ X3))) ◇ (X0 ◇ X0)) ◇ ((X2 ◇ X2) ◇ X4)) = X4 := superpose eq826 eq1290 -- forward demodulation 1290,826
  have eq1375 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (((X3 ◇ X2) ◇ X4) ◇ (X5 ◇ X4))) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X3 ◇ X2) ◇ X5)) := superpose eq1306 eq1243 -- forward demodulation 1243,1306
  have eq1379 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X5 ◇ X5) ◇ (((X6 ◇ X5) ◇ (X2 ◇ X3)) ◇ X4)) ◇ (X5 ◇ X6)) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X3 ◇ X2) ◇ X4)) := superpose eq1306 eq1236 -- forward demodulation 1236,1306
  have eq1424 (X0 X2 X4 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X4)) = X4 := superpose eq1220 eq1346 -- forward demodulation 1346,1220
  have eq1442 (X2 X3 X4 X5 : G) : ((X2 ◇ X2) ◇ (((X3 ◇ X2) ◇ X4) ◇ (X5 ◇ X4))) = (X5 ◇ (X3 ◇ X2)) := superpose eq1220 eq1375 -- forward demodulation 1375,1220
  have eq1446 (X2 X3 X4 X5 X6 : G) : (X4 ◇ (X3 ◇ X2)) = (((X5 ◇ X5) ◇ (((X6 ◇ X5) ◇ (X2 ◇ X3)) ◇ X4)) ◇ (X5 ◇ X6)) := superpose eq1220 eq1379 -- forward demodulation 1379,1220
  have eq1473 (X2 X4 : G) : (X4 ◇ (X2 ◇ X2)) = X4 := superpose eq1306 eq1424 -- forward demodulation 1424,1306
  have eq1477 (X2 X3 X4 X5 : G) : (X5 ◇ (X3 ◇ X2)) = ((X5 ◇ X4) ◇ ((X3 ◇ X2) ◇ X4)) := superpose eq1306 eq1442 -- forward demodulation 1442,1306
  have eq1481 (X2 X3 X4 X5 X6 : G) : (X4 ◇ (X3 ◇ X2)) = ((X4 ◇ ((X6 ◇ X5) ◇ (X2 ◇ X3))) ◇ (X5 ◇ X6)) := superpose eq1306 eq1446 -- forward demodulation 1446,1306
  have eq1665 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4)))) ◇ ((X0 ◇ X5) ◇ (X6 ◇ X5))) = (((X7 ◇ X7) ◇ (((X8 ◇ X7) ◇ (((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3))))) ◇ X6)) ◇ (X7 ◇ X8)) := superpose eq332 eq10 -- superposition 10,332
  have eq1667 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4)))) ◇ ((X0 ◇ X5) ◇ (X6 ◇ X5))) ◇ ((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4)))) ◇ ((X0 ◇ X5) ◇ (X6 ◇ X5)))) ◇ ((((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3)))) ◇ ((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4)))) ◇ ((X0 ◇ X5) ◇ (X6 ◇ X5)))) ◇ X7) ◇ (X8 ◇ X7))) ◇ X6) = X8 := superpose eq332 eq11 -- superposition 11,332
  have eq1681 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3)))) = (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3))) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3)))) ◇ X0) := superpose eq332 eq517 -- superposition 517,332
  have eq1683 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3)))) = ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2))) ◇ X0) := superpose eq1477 eq1681 -- forward demodulation 1681,1477
  have eq1695 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X8 ◇ X7) ◇ (((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3)))) ◇ ((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4)))) ◇ ((X0 ◇ X5) ◇ (X6 ◇ X5)))) ◇ X7)) ◇ X6) = X8 := superpose eq1220 eq1667 -- forward demodulation 1667,1220
  have eq1697 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4)))) ◇ ((X0 ◇ X5) ◇ (X6 ◇ X5))) = ((X6 ◇ ((X8 ◇ X7) ◇ (((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3)))))) ◇ (X7 ◇ X8)) := superpose eq1306 eq1665 -- forward demodulation 1665,1306
  have eq1850 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X0) = (((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3)))) := superpose eq518 eq1683 -- forward demodulation 1683,518
  have eq1862 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : ((X8 ◇ ((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3)))) ◇ ((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4)))) ◇ ((X0 ◇ X5) ◇ (X6 ◇ X5))))) ◇ X6) = X8 := superpose eq1477 eq1695 -- forward demodulation 1695,1477
  have eq1864 (X0 X1 X2 X3 X4 X5 X6 : G) : (X6 ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))))) = ((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4)))) ◇ ((X0 ◇ X5) ◇ (X6 ◇ X5))) := superpose eq1481 eq1697 -- forward demodulation 1697,1481
  have eq2009 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X0) = (((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ ((X0 ◇ X3) ◇ X4)) := superpose eq1220 eq1850 -- forward demodulation 1850,1220
  have eq2021 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : ((X8 ◇ ((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3)))) ◇ ((X6 ◇ X5) ◇ (X0 ◇ X5)))) ◇ X6) = X8 := superpose eq1220 eq1862 -- forward demodulation 1862,1220
  have eq2023 (X0 X1 X2 X3 X4 X5 X6 : G) : (X6 ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ (X0 ◇ X3))) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))))) = ((X6 ◇ X5) ◇ (X0 ◇ X5)) := superpose eq1220 eq1864 -- forward demodulation 1864,1220
  have eq2150 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X0) = (((X1 ◇ X2) ◇ (X4 ◇ ((X2 ◇ X1) ◇ X3))) ◇ ((X0 ◇ X3) ◇ X4)) := superpose eq1306 eq2009 -- forward demodulation 2009,1306
  have eq2157 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : ((X8 ◇ ((((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X4))) ◇ ((X0 ◇ X3) ◇ X4)) ◇ ((X6 ◇ X5) ◇ (X0 ◇ X5)))) ◇ X6) = X8 := superpose eq1220 eq2021 -- forward demodulation 2021,1220
  have eq2159 (X0 X5 X6 : G) : (X6 ◇ X0) = ((X6 ◇ X5) ◇ (X0 ◇ X5)) := superpose eq332 eq2023 -- forward demodulation 2023,332
  have eq2251 (X0 X1 X2 X3 X4 X5 X6 X8 : G) : ((X8 ◇ ((((X1 ◇ X2) ◇ (X4 ◇ ((X2 ◇ X1) ◇ X3))) ◇ ((X0 ◇ X3) ◇ X4)) ◇ ((X6 ◇ X5) ◇ (X0 ◇ X5)))) ◇ X6) = X8 := superpose eq1306 eq2157 -- forward demodulation 2157,1306
  have eq2320 (X0 X1 X2 X3 X4 X6 X8 : G) : ((X8 ◇ ((((X1 ◇ X2) ◇ (X4 ◇ ((X2 ◇ X1) ◇ X3))) ◇ ((X0 ◇ X3) ◇ X4)) ◇ (X6 ◇ X0))) ◇ X6) = X8 := superpose eq2159 eq2251 -- forward demodulation 2251,2159
  have eq2358 (X0 X1 X2 X6 X8 : G) : ((X8 ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X0) ◇ (X6 ◇ X0))) ◇ X6) = X8 := superpose eq2150 eq2320 -- forward demodulation 2320,2150
  have eq2372 (X1 X2 X6 X8 : G) : ((X8 ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X6)) ◇ X6) = X8 := superpose eq2159 eq2358 -- forward demodulation 2358,2159
  have eq2380 (X1 X6 X8 : G) : ((X8 ◇ ((X1 ◇ X1) ◇ X6)) ◇ X6) = X8 := superpose eq2159 eq2372 -- forward demodulation 2372,2159
  have eq2457 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1286 eq7 -- superposition 7,1286
  have eq2487 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq1477 eq2457 -- forward demodulation 2457,1477
  have eq3127 (X0 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq2380 eq2487 -- superposition 2487,2380
  have eq3135 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X3))) = ((X1 ◇ X3) ◇ X0) := superpose eq2380 eq2159 -- superposition 2159,2380
  have eq3146 (X0 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0)) := superpose eq3135 eq3127 -- forward demodulation 3127,3135
  have eq3189 (X0 : G) : sK0 ≠ (sK0 ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq1306 eq3146 -- forward demodulation 3146,1306
  subsumption eq3189 eq1473

theorem Equation42323216_implies_Equation122699868 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation122699868 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation122704164 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation122704164 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation122704989 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation122704989 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation122705861_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation122705861 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X4) ◇ (X0 ◇ X4))) ◇ (X3 ◇ X2)) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X6) ◇ (X7 ◇ X6))) ◇ ((X4 ◇ X3) ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X4) ◇ X5) ◇ (X0 ◇ X5))))) = X7 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ (X0 ◇ (X6 ◇ (X4 ◇ X3)))) ◇ ((((X3 ◇ X4) ◇ X5) ◇ (X0 ◇ X5)) ◇ (X2 ◇ X2))) = X6 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X6 ◇ X6) ◇ (((X5 ◇ X4) ◇ X7) ◇ (X0 ◇ X7))) = (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ (X4 ◇ X5)) ◇ X0)) ◇ (X3 ◇ X2)) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 : G) : (((X0 ◇ X1) ◇ ((X2 ◇ X3) ◇ X1)) ◇ (X3 ◇ X2)) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq17 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ (X2 ◇ X3)) ◇ X0) ◇ ((((X3 ◇ X2) ◇ X5) ◇ (X0 ◇ X5)) ◇ (X4 ◇ X4))) = X1 := superpose eq6 eq11 -- superposition 11,6
  have eq18 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ (X2 ◇ X3)) ◇ X0) ◇ (((X3 ◇ X2) ◇ X4) ◇ (X0 ◇ X4))) = X1 := superpose eq11 eq11 -- superposition 11,11
  have eq55 (X0 X1 X2 X3 : G) : ((X0 ◇ (X1 ◇ X2)) ◇ X3) = (X0 ◇ (X3 ◇ (X2 ◇ X1))) := superpose eq9 eq6 -- superposition 6,9
  have eq291 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ X7) = (((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ (X3 ◇ X4)))) ◇ (X7 ◇ ((X6 ◇ X6) ◇ (((X4 ◇ X3) ◇ X5) ◇ (X2 ◇ X5))))) := superpose eq9 eq55 -- superposition 55,9
  have eq297 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X1 ◇ (X3 ◇ X2)))) = X0 := superpose eq55 eq11 -- superposition 11,55
  have eq306 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X1) ◇ ((((X2 ◇ X3) ◇ X4) ◇ (X5 ◇ X4)) ◇ (X1 ◇ X0))) ◇ (X3 ◇ X2)) = X5 := superpose eq55 eq6 -- superposition 6,55
  have eq315 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X4 ◇ X4) ◇ (X5 ◇ (X6 ◇ (X1 ◇ (X0 ◇ (X3 ◇ X2)))))) ◇ ((((X0 ◇ (X1 ◇ (X2 ◇ X3))) ◇ X7) ◇ (X5 ◇ X7)) ◇ (X8 ◇ X8))) = X6 := superpose eq55 eq9 -- superposition 9,55
  have eq328 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X4 ◇ X4) ◇ (((((X0 ◇ (X1 ◇ (X2 ◇ X3))) ◇ X7) ◇ (X5 ◇ X7)) ◇ (X8 ◇ X8)) ◇ ((X6 ◇ (X1 ◇ (X0 ◇ (X3 ◇ X2)))) ◇ X5))) = X6 := superpose eq55 eq315 -- forward demodulation 315,55
  have eq337 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X1) ◇ ((X3 ◇ X2) ◇ ((X1 ◇ X0) ◇ (((X2 ◇ X3) ◇ X4) ◇ (X5 ◇ X4))))) = X5 := superpose eq55 eq306 -- forward demodulation 306,55
  have eq348 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ X7) = ((X1 ◇ X1) ◇ ((X7 ◇ ((X6 ◇ X6) ◇ (((X4 ◇ X3) ◇ X5) ◇ (X2 ◇ X5)))) ◇ ((X0 ◇ (X3 ◇ X4)) ◇ X2))) := superpose eq55 eq291 -- forward demodulation 291,55
  have eq359 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X4 ◇ X4) ◇ ((((X0 ◇ (X1 ◇ (X2 ◇ X3))) ◇ X7) ◇ (X5 ◇ X7)) ◇ (((X6 ◇ (X1 ◇ (X0 ◇ (X3 ◇ X2)))) ◇ X5) ◇ (X8 ◇ X8)))) = X6 := superpose eq55 eq328 -- forward demodulation 328,55
  have eq376 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ X7) = ((X1 ◇ X1) ◇ (X7 ◇ (((X0 ◇ (X3 ◇ X4)) ◇ X2) ◇ ((((X4 ◇ X3) ◇ X5) ◇ (X2 ◇ X5)) ◇ (X6 ◇ X6))))) := superpose eq55 eq348 -- forward demodulation 348,55
  have eq386 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X4 ◇ X4) ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X3))) ◇ X7) ◇ ((((X6 ◇ (X1 ◇ (X0 ◇ (X3 ◇ X2)))) ◇ X5) ◇ (X8 ◇ X8)) ◇ (X7 ◇ X5)))) = X6 := superpose eq55 eq359 -- forward demodulation 359,55
  have eq399 (X0 X1 X7 : G) : (X0 ◇ X7) = ((X1 ◇ X1) ◇ (X7 ◇ X0)) := superpose eq17 eq376 -- forward demodulation 376,17
  have eq408 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X4 ◇ X4) ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X3))) ◇ X7) ◇ (((X6 ◇ (X1 ◇ (X0 ◇ (X3 ◇ X2)))) ◇ X5) ◇ ((X7 ◇ X5) ◇ (X8 ◇ X8))))) = X6 := superpose eq55 eq386 -- forward demodulation 386,55
  have eq423 (X0 X1 X2 X3 X5 X6 X7 X8 : G) : ((((X6 ◇ (X1 ◇ (X0 ◇ (X3 ◇ X2)))) ◇ X5) ◇ ((X7 ◇ X5) ◇ (X8 ◇ X8))) ◇ ((X0 ◇ (X1 ◇ (X2 ◇ X3))) ◇ X7)) = X6 := superpose eq399 eq408 -- forward demodulation 408,399
  have eq438 (X0 X1 X2 X3 X5 X6 X7 X8 : G) : (((X6 ◇ (X1 ◇ (X0 ◇ (X3 ◇ X2)))) ◇ X5) ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X3))) ◇ X7) ◇ ((X8 ◇ X8) ◇ (X7 ◇ X5)))) = X6 := superpose eq55 eq423 -- forward demodulation 423,55
  have eq452 (X0 X1 X2 X3 X5 X6 X7 : G) : (((X6 ◇ (X1 ◇ (X0 ◇ (X3 ◇ X2)))) ◇ X5) ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X3))) ◇ X7) ◇ (X5 ◇ X7))) = X6 := superpose eq399 eq438 -- forward demodulation 438,399
  have eq465 (X0 X1 X2 X3 X5 X6 X7 : G) : (((X6 ◇ (X1 ◇ (X0 ◇ (X3 ◇ X2)))) ◇ X5) ◇ ((X0 ◇ (X7 ◇ ((X2 ◇ X3) ◇ X1))) ◇ (X5 ◇ X7))) = X6 := superpose eq55 eq452 -- forward demodulation 452,55
  have eq478 (X0 X1 X2 X3 X5 X6 X7 : G) : (((X6 ◇ (X1 ◇ (X0 ◇ (X3 ◇ X2)))) ◇ X5) ◇ (X0 ◇ ((X5 ◇ X7) ◇ (((X2 ◇ X3) ◇ X1) ◇ X7)))) = X6 := superpose eq55 eq465 -- forward demodulation 465,55
  have eq488 (X0 X1 X2 X3 X5 X6 X7 : G) : ((X6 ◇ (X5 ◇ ((X0 ◇ (X3 ◇ X2)) ◇ X1))) ◇ (X0 ◇ ((X5 ◇ X7) ◇ (((X2 ◇ X3) ◇ X1) ◇ X7)))) = X6 := superpose eq55 eq478 -- forward demodulation 478,55
  have eq497 (X0 X1 X2 X3 X5 X6 X7 : G) : (X6 ◇ ((X0 ◇ ((X5 ◇ X7) ◇ (((X2 ◇ X3) ◇ X1) ◇ X7))) ◇ (((X0 ◇ (X3 ◇ X2)) ◇ X1) ◇ X5))) = X6 := superpose eq55 eq488 -- forward demodulation 488,55
  have eq505 (X0 X1 X2 X3 X5 X6 X7 : G) : (X6 ◇ (X0 ◇ ((((X0 ◇ (X3 ◇ X2)) ◇ X1) ◇ X5) ◇ ((((X2 ◇ X3) ◇ X1) ◇ X7) ◇ (X5 ◇ X7))))) = X6 := superpose eq55 eq497 -- forward demodulation 497,55
  have eq512 (X0 X1 X2 X3 X5 X6 X7 : G) : (X6 ◇ (X0 ◇ (((X0 ◇ (X1 ◇ (X2 ◇ X3))) ◇ X5) ◇ ((((X2 ◇ X3) ◇ X1) ◇ X7) ◇ (X5 ◇ X7))))) = X6 := superpose eq55 eq505 -- forward demodulation 505,55
  have eq518 (X0 X6 : G) : (X6 ◇ (X0 ◇ X0)) = X6 := superpose eq18 eq512 -- forward demodulation 512,18
  have eq580 (X0 X2 X3 X4 X5 X6 X7 : G) : (X4 ◇ X4) = (X0 ◇ (((((X0 ◇ X5) ◇ ((X3 ◇ X2) ◇ X5)) ◇ X6) ◇ ((X2 ◇ X3) ◇ X6)) ◇ (X7 ◇ X7))) := superpose eq8 eq9 -- superposition 9,8
  have eq592 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X3))) = ((X0 ◇ ((X8 ◇ X9) ◇ ((X4 ◇ X5) ◇ ((X6 ◇ X6) ◇ (((X5 ◇ X4) ◇ X7) ◇ (X2 ◇ X7)))))) ◇ (X9 ◇ X8)) := superpose eq8 eq11 -- superposition 11,8
  have eq595 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X3))) = (X0 ◇ ((X9 ◇ X8) ◇ (((X4 ◇ X5) ◇ ((X6 ◇ X6) ◇ (((X5 ◇ X4) ◇ X7) ◇ (X2 ◇ X7)))) ◇ (X8 ◇ X9)))) := superpose eq55 eq592 -- forward demodulation 592,55
  have eq607 (X0 X2 X3 X4 X5 X6 X7 : G) : (X4 ◇ X4) = (X0 ◇ ((((X0 ◇ X5) ◇ ((X3 ◇ X2) ◇ X5)) ◇ X6) ◇ ((X7 ◇ X7) ◇ (X6 ◇ (X2 ◇ X3))))) := superpose eq55 eq580 -- forward demodulation 580,55
  have eq655 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X3))) = (X0 ◇ ((X9 ◇ X8) ◇ ((X4 ◇ X5) ◇ ((X8 ◇ X9) ◇ ((((X5 ◇ X4) ◇ X7) ◇ (X2 ◇ X7)) ◇ (X6 ◇ X6)))))) := superpose eq55 eq595 -- forward demodulation 595,55
  have eq667 (X0 X2 X3 X4 X5 X6 : G) : (X4 ◇ X4) = (X0 ◇ ((((X0 ◇ X5) ◇ ((X3 ◇ X2) ◇ X5)) ◇ X6) ◇ ((X2 ◇ X3) ◇ X6))) := superpose eq399 eq607 -- forward demodulation 607,399
  have eq713 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X3))) = (X0 ◇ ((X9 ◇ X8) ◇ ((X4 ◇ X5) ◇ ((X8 ◇ X9) ◇ (((X5 ◇ X4) ◇ X7) ◇ ((X6 ◇ X6) ◇ (X7 ◇ X2))))))) := superpose eq55 eq655 -- forward demodulation 655,55
  have eq725 (X0 X2 X3 X4 X5 X6 : G) : (X4 ◇ X4) = (X0 ◇ (((X0 ◇ X5) ◇ (X6 ◇ (X5 ◇ (X3 ◇ X2)))) ◇ ((X2 ◇ X3) ◇ X6))) := superpose eq55 eq667 -- forward demodulation 667,55
  have eq770 (X0 X1 X2 X3 X4 X5 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X3))) = (X0 ◇ ((X9 ◇ X8) ◇ ((X4 ◇ X5) ◇ ((X8 ◇ X9) ◇ (((X5 ◇ X4) ◇ X7) ◇ (X2 ◇ X7)))))) := superpose eq399 eq713 -- forward demodulation 713,399
  have eq782 (X0 X2 X3 X4 X5 X6 : G) : (X4 ◇ X4) = (X0 ◇ ((X0 ◇ X5) ◇ (((X2 ◇ X3) ◇ X6) ◇ ((X5 ◇ (X3 ◇ X2)) ◇ X6)))) := superpose eq55 eq725 -- forward demodulation 725,55
  have eq827 (X0 X1 X2 X3 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X3))) := superpose eq337 eq770 -- forward demodulation 770,337
  have eq839 (X0 X2 X3 X4 X5 X6 : G) : (X4 ◇ X4) = (X0 ◇ ((X0 ◇ X5) ◇ (((X2 ◇ X3) ◇ X6) ◇ (X5 ◇ (X6 ◇ (X2 ◇ X3)))))) := superpose eq55 eq782 -- forward demodulation 782,55
  have eq879 (X0 X2 X3 : G) : (X0 ◇ X2) = ((X0 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq399 eq827 -- forward demodulation 827,399
  have eq890 (X0 X4 : G) : (X0 ◇ X0) = (X4 ◇ X4) := superpose eq297 eq839 -- forward demodulation 839,297
  have eq1273 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq890 eq7 -- superposition 7,890
  have eq1305 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq879 eq1273 -- forward demodulation 1273,879
  have eq1571 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X6) ◇ (X7 ◇ X6))) = (((X0 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1))) ◇ (((X8 ◇ X9) ◇ (X5 ◇ X4)) ◇ X7)) ◇ (X9 ◇ X8)) := superpose eq55 eq10 -- superposition 10,55
  have eq1639 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X4 ◇ X3) ◇ X7) = (((X6 ◇ X6) ◇ (((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ (X3 ◇ X4)) ◇ X5)) ◇ (X2 ◇ X1))) ◇ (X7 ◇ X5)) := superpose eq10 eq6 -- superposition 6,10
  have eq1772 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X4 ◇ X3) ◇ X7) = ((X6 ◇ X6) ◇ ((X7 ◇ X5) ◇ ((X2 ◇ X1) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ (X3 ◇ X4)) ◇ X5))))) := superpose eq55 eq1639 -- forward demodulation 1639,55
  have eq1828 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X6) ◇ (X7 ◇ X6))) = ((X0 ◇ ((X0 ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1))) ◇ ((X9 ◇ X8) ◇ (X7 ◇ ((X8 ◇ X9) ◇ (X5 ◇ X4))))) := superpose eq55 eq1571 -- forward demodulation 1571,55
  have eq1931 (X0 X1 X2 X3 X4 X5 X7 : G) : ((X4 ◇ X3) ◇ X7) = (((X2 ◇ X1) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X2) ◇ (X3 ◇ X4)) ◇ X5))) ◇ (X7 ◇ X5)) := superpose eq399 eq1772 -- forward demodulation 1772,399
  have eq1987 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X6) ◇ (X7 ◇ X6))) = (X0 ◇ (((X9 ◇ X8) ◇ (X7 ◇ ((X8 ◇ X9) ◇ (X5 ◇ X4)))) ◇ ((X2 ◇ X1) ◇ (X0 ◇ (X1 ◇ X2))))) := superpose eq55 eq1828 -- forward demodulation 1828,55
  have eq2090 (X0 X1 X2 X3 X4 X5 X7 : G) : ((X4 ◇ X3) ◇ X7) = ((X2 ◇ X1) ◇ ((X7 ◇ X5) ◇ ((((X1 ◇ X2) ◇ (X3 ◇ X4)) ◇ X5) ◇ (X0 ◇ X0)))) := superpose eq55 eq1931 -- forward demodulation 1931,55
  have eq2146 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X6) ◇ (X7 ◇ X6))) = (X0 ◇ ((X9 ◇ X8) ◇ (((X2 ◇ X1) ◇ (X0 ◇ (X1 ◇ X2))) ◇ (((X8 ◇ X9) ◇ (X5 ◇ X4)) ◇ X7)))) := superpose eq55 eq1987 -- forward demodulation 1987,55
  have eq2248 (X1 X2 X3 X4 X5 X7 : G) : ((X4 ◇ X3) ◇ X7) = ((X2 ◇ X1) ◇ ((X7 ◇ X5) ◇ (((X1 ◇ X2) ◇ (X3 ◇ X4)) ◇ X5))) := superpose eq518 eq2090 -- forward demodulation 2090,518
  have eq2300 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X6) ◇ (X7 ◇ X6))) = (X0 ◇ ((X9 ◇ X8) ◇ ((X2 ◇ X1) ◇ ((((X8 ◇ X9) ◇ (X5 ◇ X4)) ◇ X7) ◇ ((X1 ◇ X2) ◇ X0))))) := superpose eq55 eq2146 -- forward demodulation 2146,55
  have eq2399 (X1 X2 X3 X4 X7 : G) : ((X4 ◇ X3) ◇ X7) = ((X2 ◇ X1) ◇ (X7 ◇ ((X1 ◇ X2) ◇ (X3 ◇ X4)))) := superpose eq879 eq2248 -- forward demodulation 2248,879
  have eq2445 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X6) ◇ (X7 ◇ X6))) = (X0 ◇ ((X9 ◇ X8) ◇ ((X2 ◇ X1) ◇ (((X8 ◇ X9) ◇ (X7 ◇ (X4 ◇ X5))) ◇ ((X1 ◇ X2) ◇ X0))))) := superpose eq55 eq2300 -- forward demodulation 2300,55
  have eq2581 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X6) ◇ (X7 ◇ X6))) = (X0 ◇ ((X9 ◇ X8) ◇ ((X2 ◇ X1) ◇ ((X8 ◇ X9) ◇ (((X1 ◇ X2) ◇ X0) ◇ ((X4 ◇ X5) ◇ X7)))))) := superpose eq55 eq2445 -- forward demodulation 2445,55
  have eq2700 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X6) ◇ (X7 ◇ X6))) = (X0 ◇ ((((X4 ◇ X5) ◇ X7) ◇ ((X1 ◇ X2) ◇ X0)) ◇ (X2 ◇ X1))) := superpose eq2399 eq2581 -- forward demodulation 2581,2399
  have eq2805 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X6) ◇ (X7 ◇ X6))) = (X0 ◇ (((X4 ◇ X5) ◇ X7) ◇ ((X2 ◇ X1) ◇ (X0 ◇ (X1 ◇ X2))))) := superpose eq55 eq2700 -- forward demodulation 2700,55
  have eq2898 (X0 X1 X2 X4 X5 X6 X7 : G) : (X0 ◇ (((X4 ◇ X5) ◇ X7) ◇ ((X2 ◇ X1) ◇ (X0 ◇ (X1 ◇ X2))))) = ((X7 ◇ X6) ◇ ((X4 ◇ X5) ◇ X6)) := superpose eq399 eq2805 -- forward demodulation 2805,399
  have eq2977 (X0 X1 X2 X4 X5 X7 : G) : (X7 ◇ (X4 ◇ X5)) = (X0 ◇ (((X4 ◇ X5) ◇ X7) ◇ ((X2 ◇ X1) ◇ (X0 ◇ (X1 ◇ X2))))) := superpose eq879 eq2898 -- forward demodulation 2898,879
  have eq3447 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ sK0) ◇ ((X0 ◇ X1) ◇ (sK1 ◇ (X1 ◇ X0))))) := superpose eq55 eq1305 -- superposition 1305,55
  have eq3448 (X0 X1 : G) : sK0 ≠ (sK0 ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq2977 eq3447 -- forward demodulation 3447,2977
  subsumption eq3448 eq518

theorem Equation42323216_implies_Equation122705861 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation122705861 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation125133271 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation125133271 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation121886596_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation121886596
#print axioms HNAllLaws.Equation122350887_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation122350887
#print axioms HNAllLaws.Equation122355028_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation122355028
#print axioms HNAllLaws.Equation122355125_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation122355125
#print axioms HNAllLaws.Equation122696042_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation122696042
#print axioms HNAllLaws.Equation122699868_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation122699868
#print axioms HNAllLaws.Equation42323216_implies_Equation122704164
#print axioms HNAllLaws.Equation42323216_implies_Equation122704989
#print axioms HNAllLaws.Equation122705861_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation122705861
#print axioms HNAllLaws.Equation42323216_implies_Equation125133271
