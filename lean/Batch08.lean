import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation73231955_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73231955 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ (((X5 ◇ X5) ◇ X6) ◇ (((((X3 ◇ X3) ◇ X0) ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4))) ◇ X7) ◇ ((X1 ◇ X2) ◇ X7)))) = X6 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X4 ◇ X4) ◇ X0) ◇ ((X3 ◇ X5) ◇ (X3 ◇ X5))) = ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X6) ◇ (X1 ◇ X6)))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ (((X4 ◇ X4) ◇ X5) ◇ (X0 ◇ (X1 ◇ (((X6 ◇ X6) ◇ X0) ◇ ((X3 ◇ X7) ◇ (X2 ◇ X7))))))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 : G) : (((X2 ◇ X1) ◇ (X3 ◇ X3)) ◇ ((X0 ◇ X0) ◇ X1)) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq16 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) = X0 := superpose eq6 eq12 -- superposition 12,6
  have eq31 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X4 ◇ X5) ◇ (((X1 ◇ X1) ◇ X0) ◇ ((X5 ◇ X6) ◇ (X4 ◇ X6)))) = (X0 ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3))) := superpose eq12 eq9 -- superposition 9,12
  have eq91 (X0 X2 X3 : G) : (X0 ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3))) = X0 := superpose eq6 eq31 -- forward demodulation 31,6
  have eq109 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq16 eq12 -- superposition 12,16
  have eq117 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ X3) ◇ X0) = (((X1 ◇ X1) ◇ (X0 ◇ (X2 ◇ X3))) ◇ ((X4 ◇ X5) ◇ (X4 ◇ X5))) := superpose eq16 eq9 -- superposition 9,16
  have eq133 (X0 X1 X2 X3 : G) : ((X2 ◇ X3) ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ (X2 ◇ X3))) := superpose eq91 eq117 -- forward demodulation 117,91
  have eq202 (X0 X1 X2 X3 : G) : (X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1))) = X3 := superpose eq12 eq8 -- superposition 8,12
  have eq205 (X0 X1 X2 X3 X4 X5 : G) : (X5 ◇ X5) = (X3 ◇ ((X0 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X1 ◇ X4) ◇ (X0 ◇ X4))))) := superpose eq12 eq8 -- superposition 8,12
  have eq244 (X3 X5 : G) : (X3 ◇ X3) = (X5 ◇ X5) := superpose eq6 eq205 -- forward demodulation 205,6
  have eq362 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq244 eq7 -- superposition 7,244
  have eq382 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3))) ◇ ((X5 ◇ X6) ◇ (X5 ◇ X6))) = ((X4 ◇ X2) ◇ (X0 ◇ X0)) := superpose eq244 eq9 -- superposition 9,244
  have eq383 (X1 X2 X3 X4 X5 X6 : G) : (X4 ◇ X2) = (((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3))) ◇ ((X5 ◇ X6) ◇ (X5 ◇ X6))) := superpose eq109 eq382 -- forward demodulation 382,109
  have eq423 (X1 X2 X3 X4 : G) : (X4 ◇ X2) = ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3))) := superpose eq91 eq383 -- forward demodulation 383,91
  have eq439 (X2 X3 X4 : G) : (X4 ◇ X2) = ((X4 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq133 eq423 -- forward demodulation 423,133
  have eq539 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ (X0 ◇ X0)) = (X1 ◇ (((X5 ◇ X5) ◇ (X4 ◇ X4)) ◇ ((X3 ◇ X6) ◇ (X2 ◇ X6)))) := superpose eq244 eq10 -- superposition 10,244
  have eq590 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ (X0 ◇ X0)) = (X1 ◇ (((X5 ◇ X5) ◇ (X4 ◇ X4)) ◇ (X3 ◇ X2))) := superpose eq439 eq539 -- forward demodulation 539,439
  have eq691 (X0 X1 X2 X3 X5 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ (X0 ◇ X0)) = (X1 ◇ ((X5 ◇ X5) ◇ (X3 ◇ X2))) := superpose eq109 eq590 -- forward demodulation 590,109
  have eq763 (X1 X2 X3 X5 : G) : (X1 ◇ (X2 ◇ X3)) = (X1 ◇ ((X5 ◇ X5) ◇ (X3 ◇ X2))) := superpose eq109 eq691 -- forward demodulation 691,109
  have eq824 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3)))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3)))) ◇ sK1) ◇ sK2))) := superpose eq9 eq362 -- superposition 362,9
  have eq828 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3)))) ◇ sK0) ◇ (((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3)))) ◇ sK1))) := superpose eq439 eq824 -- forward demodulation 824,439
  have eq829 (X0 X1 X3 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X1) ◇ ((X0 ◇ X3) ◇ (X1 ◇ X3))) ◇ sK0) ◇ (((X0 ◇ X1) ◇ ((X0 ◇ X3) ◇ (X1 ◇ X3))) ◇ sK1))) := superpose eq763 eq828 -- forward demodulation 828,763
  have eq830 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ sK0) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ sK1))) := superpose eq439 eq829 -- forward demodulation 829,439
  subsumption eq830 eq202

theorem Equation42323216_implies_Equation73231955 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73231955 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73287395 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73287395 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73290663 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73290663 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation73294472_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73294472 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ ((X0 ◇ (X1 ◇ X2)) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X4 ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X1) ◇ X3) ◇ ((X0 ◇ (X1 ◇ X2)) ◇ X3))))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((((((X2 ◇ X1) ◇ X3) ◇ ((X0 ◇ (X1 ◇ X2)) ◇ X3)) ◇ (X1 ◇ X1)) ◇ X4) ◇ ((X5 ◇ X0) ◇ X4))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X2) = ((((X1 ◇ X2) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3)) ◇ (((((X0 ◇ (X2 ◇ X1)) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3)) ◇ X4) ◇ (X0 ◇ X4))) := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ (((X3 ◇ (X1 ◇ X2)) ◇ X4) ◇ ((X0 ◇ ((X1 ◇ X2) ◇ X3)) ◇ X4))) ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq20 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ (X1 ◇ X1)) ◇ (((((X0 ◇ (X2 ◇ X2)) ◇ (((X4 ◇ X2) ◇ X5) ◇ ((X1 ◇ (X2 ◇ X4)) ◇ X5))) ◇ X1) ◇ X6) ◇ (X0 ◇ X6))))) = X3 := superpose eq9 eq9 -- superposition 9,9
  have eq21 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X1) ◇ (((X4 ◇ (X1 ◇ X2)) ◇ X5) ◇ ((X0 ◇ ((X1 ◇ X2) ◇ X4)) ◇ X5))) ◇ X0)))) = X3 := superpose eq6 eq9 -- superposition 9,6
  have eq22 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X2) ◇ ((X3 ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X1) ◇ (X4 ◇ ((X0 ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2))) ◇ (((X5 ◇ (X1 ◇ X2)) ◇ X6) ◇ ((X4 ◇ ((X1 ◇ X2) ◇ X5)) ◇ X6))))) ◇ X0)))) = X3 := superpose eq9 eq9 -- superposition 9,9
  have eq23 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X5 ◇ (X1 ◇ X1)) ◇ (X2 ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (((X3 ◇ X1) ◇ X4) ◇ ((X2 ◇ (X1 ◇ X3)) ◇ X4))))))) = X5 := superpose eq9 eq6 -- superposition 6,9
  have eq25 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (((((X0 ◇ (X2 ◇ X2)) ◇ (((X3 ◇ X2) ◇ X4) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ X4))) ◇ X1) ◇ X5) ◇ (X0 ◇ X5))) := superpose eq9 eq6 -- superposition 6,9
  have eq49 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X0 ◇ X0) ◇ (X2 ◇ ((X3 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X1) ◇ ((X2 ◇ (X0 ◇ X0)) ◇ (((X1 ◇ X0) ◇ (((X4 ◇ (X0 ◇ X1)) ◇ X5) ◇ ((X6 ◇ ((X0 ◇ X1) ◇ X4)) ◇ X5))) ◇ X6)))))) = X3 := superpose eq12 eq9 -- superposition 9,12
  have eq64 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((((X0 ◇ ((X5 ◇ (X1 ◇ X1)) ◇ (X2 ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (((X3 ◇ X1) ◇ X4) ◇ ((X2 ◇ (X1 ◇ X3)) ◇ X4)))))) ◇ (X1 ◇ X1)) ◇ X6) ◇ ((X7 ◇ X5) ◇ X6))) = X7 := superpose eq9 eq10 -- superposition 10,9
  have eq345 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ ((((((X3 ◇ X3) ◇ (X1 ◇ X1)) ◇ (((X4 ◇ X1) ◇ X5) ◇ ((X2 ◇ (X1 ◇ X4)) ◇ X5))) ◇ X2) ◇ (((X6 ◇ X3) ◇ X7) ◇ ((X0 ◇ (X3 ◇ X6)) ◇ X7))) ◇ X0)) := superpose eq6 eq25 -- superposition 25,6
  have eq834 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((((X0 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X0) ◇ X3) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X2)) ◇ X3))) ◇ (X0 ◇ X1))) := superpose eq6 eq20 -- superposition 20,6
  have eq1148 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = ((X1 ◇ X1) ◇ (((X0 ◇ X1) ◇ ((((X1 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X1) ◇ X3) ◇ (((X1 ◇ X0) ◇ (X1 ◇ X2)) ◇ X3))) ◇ (X1 ◇ X0))) ◇ (X0 ◇ X1))) := superpose eq834 eq6 -- superposition 6,834
  have eq2075 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (((X1 ◇ (X0 ◇ X0)) ◇ X2) ◇ ((X0 ◇ ((X0 ◇ X0) ◇ X1)) ◇ X2))) ◇ X0) := superpose eq6 eq22 -- superposition 22,6
  have eq2089 (X0 X3 X4 X5 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X3 ◇ X0) ◇ X4) ◇ ((X5 ◇ (X0 ◇ X3)) ◇ X4))) ◇ X5)) := superpose eq2075 eq345 -- superposition 345,2075
  have eq2289 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq2089 eq1148 -- superposition 1148,2089
  have eq2297 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))))) = X1 := superpose eq2289 eq6 -- superposition 6,2289
  have eq2356 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq6 eq2297 -- superposition 2297,6
  have eq2542 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (((X3 ◇ X0) ◇ X4) ◇ ((X2 ◇ (X0 ◇ X3)) ◇ X4))))))) = X1 := superpose eq2356 eq23 -- superposition 23,2356
  have eq2549 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X2) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X0) ◇ (((X3 ◇ (X0 ◇ X2)) ◇ X4) ◇ ((X5 ◇ ((X0 ◇ X2) ◇ X3)) ◇ X4))) ◇ X5)))))) := superpose eq2356 eq49 -- superposition 49,2356
  have eq2660 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq21 eq2549 -- forward demodulation 2549,21
  have eq2667 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (X2 ◇ X2)))) = X1 := superpose eq6 eq2542 -- forward demodulation 2542,6
  have eq2770 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X1 ◇ X0) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ X2)) := superpose eq2660 eq10 -- superposition 10,2660
  have eq2774 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X2 ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (((X3 ◇ X0) ◇ X4) ◇ ((X2 ◇ (X0 ◇ X3)) ◇ X4)))))) := superpose eq2660 eq64 -- superposition 64,2660
  have eq2977 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X0) = (X1 ◇ ((X0 ◇ X0) ◇ (X2 ◇ ((X1 ◇ (X0 ◇ X0)) ◇ (((X3 ◇ X0) ◇ X4) ◇ ((X2 ◇ (X0 ◇ X3)) ◇ X4)))))) := superpose eq2660 eq2774 -- forward demodulation 2774,2660
  have eq2981 (X0 X1 X2 : G) : (X0 ◇ X0) = (((X1 ◇ X0) ◇ X2) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ X2)) := superpose eq2660 eq2770 -- forward demodulation 2770,2660
  have eq3007 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq9 eq2977 -- forward demodulation 2977,9
  have eq3211 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ (X3 ◇ (X1 ◇ X2))) ◇ (X0 ◇ X0))) = X3 := superpose eq3007 eq6 -- superposition 6,3007
  have eq3231 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (((X2 ◇ X1) ◇ X3) ◇ ((X4 ◇ (X1 ◇ X2)) ◇ X3))) ◇ X4)) := superpose eq3007 eq2089 -- superposition 2089,3007
  have eq3241 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq3007 eq7 -- superposition 7,3007
  have eq3242 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X0) ◇ (((X2 ◇ X1) ◇ X3) ◇ ((X4 ◇ (X1 ◇ X2)) ◇ X3))) = X4 := superpose eq3007 eq6 -- superposition 6,3007
  have eq3289 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3))) := superpose eq3007 eq6 -- superposition 6,3007
  have eq3325 (X0 X1 X4 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X4 ◇ X4)) := superpose eq3242 eq3231 -- forward demodulation 3231,3242
  have eq3565 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X1) = ((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((((X0 ◇ X0) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4))) := superpose eq3325 eq11 -- superposition 11,3325
  have eq3597 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) := superpose eq3289 eq3565 -- forward demodulation 3565,3289
  have eq4036 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X2) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ (X1 ◇ X1)) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3))) := superpose eq3597 eq6 -- superposition 6,3597
  have eq4049 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = ((X0 ◇ X0) ◇ X2) := superpose eq3289 eq4036 -- forward demodulation 4036,3289
  have eq4302 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq4049 eq3241 -- superposition 3241,4049
  have eq5554 (X0 X1 X2 X3 : G) : (X3 ◇ X0) = ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X3)) ◇ (X1 ◇ X2))) ◇ (X0 ◇ X0))) := superpose eq2981 eq6 -- superposition 6,2981
  have eq5565 (X0 X3 : G) : (X3 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X3)) := superpose eq3211 eq5554 -- forward demodulation 5554,3211
  have eq5617 (X0 X1 : G) : ((X1 ◇ X0) ◇ (X1 ◇ X1)) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X1)) := superpose eq5565 eq5565 -- superposition 5565,5565
  have eq5628 (X0 X1 X2 : G) : (X1 ◇ (X2 ◇ X2)) = (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq4049 eq5565 -- superposition 5565,4049
  have eq5677 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X2 ◇ X2) ◇ (X1 ◇ X0)) := superpose eq5565 eq4049 -- superposition 4049,5565
  have eq5735 (X0 X1 X2 : G) : (X1 ◇ (X2 ◇ X2)) = (X1 ◇ (X0 ◇ X0)) := superpose eq5677 eq5628 -- forward demodulation 5628,5677
  have eq5743 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq5677 eq5617 -- forward demodulation 5617,5677
  have eq5784 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X1 ◇ X2) ◇ (X0 ◇ X0)) := superpose eq3007 eq5743 -- superposition 5743,3007
  have eq5806 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (X0 ◇ (X1 ◇ X1)))) = X0 := superpose eq5743 eq2667 -- superposition 2667,5743
  have eq5807 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X1 ◇ X2)))) = X0 := superpose eq5743 eq6 -- superposition 6,5743
  have eq5887 (X0 X1 X2 : G) : ((X0 ◇ (X1 ◇ X2)) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X0))) = X0 := superpose eq5677 eq5807 -- forward demodulation 5807,5677
  have eq5888 (X0 X1 : G) : ((X0 ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) = X0 := superpose eq5677 eq5806 -- forward demodulation 5806,5677
  have eq5906 (X0 X1 X2 : G) : ((X0 ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1)) = X0 := superpose eq5784 eq5887 -- forward demodulation 5887,5784
  have eq5907 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq5784 eq5888 -- forward demodulation 5888,5784
  have eq5983 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2))) = X0 := superpose eq5907 eq6 -- superposition 6,5907
  have eq5984 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X2 ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ X3) ◇ (X0 ◇ X3))))) = X2 := superpose eq5907 eq9 -- superposition 9,5907
  have eq6022 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X2) ◇ ((X3 ◇ ((X1 ◇ X1) ◇ X0)) ◇ X2))) = X3 := superpose eq5907 eq6 -- superposition 6,5907
  have eq6023 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ ((X3 ◇ X0) ◇ X2))) = X3 := superpose eq5907 eq6 -- superposition 6,5907
  have eq6027 (X0 X1 X2 X3 : G) : (((X3 ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ X0) ◇ X2)) = X3 := superpose eq5677 eq6023 -- forward demodulation 6023,5677
  have eq6028 (X0 X1 X2 X3 : G) : (((X3 ◇ ((X1 ◇ X1) ◇ X0)) ◇ X2) ◇ (X0 ◇ X2)) = X3 := superpose eq5677 eq6022 -- forward demodulation 6022,5677
  have eq6033 (X0 X1 X2 X3 : G) : (((X2 ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ X3) ◇ (X0 ◇ X3))) ◇ X0) = X2 := superpose eq5677 eq5984 -- forward demodulation 5984,5677
  have eq6034 (X0 X1 X2 : G) : ((X0 ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) = X0 := superpose eq5677 eq5983 -- forward demodulation 5983,5677
  have eq6060 (X0 X1 X2 X3 : G) : ((X2 ◇ (((X1 ◇ X1) ◇ X3) ◇ (X0 ◇ X3))) ◇ X0) = X2 := superpose eq5907 eq6033 -- forward demodulation 6033,5907
  have eq6334 (X0 X1 X2 X3 : G) : (X0 ◇ (X2 ◇ X1)) = ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3))) := superpose eq5906 eq6 -- superposition 6,5906
  have eq6341 (X0 X1 X2 X3 : G) : (X0 ◇ (X2 ◇ X1)) = ((X0 ◇ X3) ◇ ((X2 ◇ X1) ◇ X3)) := superpose eq5677 eq6334 -- forward demodulation 6334,5677
  have eq6916 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X2 ◇ X2) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK1) ◇ sK2))) := superpose eq5735 eq4302 -- superposition 4302,5735
  have eq6939 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK1))) := superpose eq6341 eq6916 -- forward demodulation 6916,6341
  have eq7054 (X0 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq2660 eq6939 -- forward demodulation 6939,2660
  have eq9024 (X0 X1 X3 : G) : (X0 ◇ X1) = ((X0 ◇ X3) ◇ (X1 ◇ X3)) := superpose eq6034 eq6028 -- superposition 6028,6034
  have eq9485 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X1) ◇ X2) ◇ X3) = (X0 ◇ (X3 ◇ (((X4 ◇ X4) ◇ X1) ◇ X2))) := superpose eq6027 eq9024 -- superposition 9024,6027
  have eq9968 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((X2 ◇ X2) ◇ sK0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (sK1 ◇ X1)))) := superpose eq6060 eq7054 -- superposition 7054,6060
  have eq9994 (X1 X2 : G) : sK0 ≠ (((sK1 ◇ X1) ◇ (sK1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ sK0)) := superpose eq9485 eq9968 -- forward demodulation 9968,9485
  have eq10096 (X2 : G) : sK0 ≠ (sK0 ◇ (X2 ◇ X2)) := superpose eq5677 eq9994 -- forward demodulation 9994,5677
  subsumption eq10096 eq5907

theorem Equation42323216_implies_Equation73294472 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73294472 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73298835 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73298835 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73299635 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73299635 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73300470 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73300470 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation75621653_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation75621653 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ ((((X4 ◇ X4) ◇ X4) ◇ (X5 ◇ (X1 ◇ X2))) ◇ (((((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3)) ◇ X5))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : ((((((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4) ◇ ((((X5 ◇ X5) ◇ X5) ◇ X0) ◇ (X4 ◇ (X2 ◇ X3)))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X3) ◇ (X0 ◇ (X3 ◇ (((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ (X1 ◇ X1)))))) = X1 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ ((((X4 ◇ X4) ◇ X4) ◇ (((((X0 ◇ X0) ◇ X0) ◇ (X5 ◇ X2)) ◇ (X3 ◇ X5)) ◇ X1)) ◇ X0)) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq24 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ X0) ◇ (((((X1 ◇ X1) ◇ X1) ◇ (X6 ◇ (((X0 ◇ X0) ◇ X0) ◇ (X5 ◇ X3)))) ◇ ((X4 ◇ X5) ◇ X6)) ◇ (X3 ◇ X4)))) = X2 := superpose eq6 eq8 -- superposition 8,6
  have eq30 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ (X3 ◇ (((((X0 ◇ X0) ◇ X0) ◇ (X4 ◇ X5)) ◇ (X6 ◇ X4)) ◇ X7))) ◇ (((((X1 ◇ X1) ◇ X1) ◇ X0) ◇ (X7 ◇ (X5 ◇ X6))) ◇ X3))) = X2 := superpose eq6 eq8 -- superposition 8,6
  have eq40 (X0 X1 X2 X3 X4 X5 X6 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ (((((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ (((X1 ◇ X1) ◇ X1) ◇ (X4 ◇ X5)))) ◇ ((X6 ◇ X4) ◇ X3)) ◇ (X5 ◇ X6))) ◇ X0)) = X2 := superpose eq6 eq8 -- superposition 8,6
  have eq43 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2)) ◇ X5) ◇ X6) ◇ (X0 ◇ (X6 ◇ (((X0 ◇ X0) ◇ X0) ◇ (X5 ◇ (X3 ◇ X4)))))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq98 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ (((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ X4)))) ◇ ((X5 ◇ X3) ◇ X2)) ◇ (X4 ◇ X5)) ◇ ((((X6 ◇ X6) ◇ X6) ◇ X1) ◇ X0)) = X6 := superpose eq6 eq9 -- superposition 9,6
  have eq112 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X0 ◇ X0) ◇ X0) ◇ X1) ◇ (X2 ◇ (X3 ◇ X4))) ◇ X5) ◇ ((((X6 ◇ X6) ◇ X6) ◇ X0) ◇ (X5 ◇ (((((X1 ◇ X1) ◇ X1) ◇ (X7 ◇ X3)) ◇ (X4 ◇ X7)) ◇ X2)))) = X6 := superpose eq9 eq6 -- superposition 6,9
  have eq147 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ (X2 ◇ (((X0 ◇ X0) ◇ X0) ◇ (((((X3 ◇ X3) ◇ X3) ◇ (X4 ◇ X3)) ◇ (X2 ◇ X4)) ◇ ((X5 ◇ X5) ◇ X5))))) ◇ ((((X6 ◇ X6) ◇ X6) ◇ (X0 ◇ X1)) ◇ X5)) = X6 := superpose eq11 eq11 -- superposition 11,11
  have eq2519 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (X0 ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X2 ◇ X2) ◇ X2)) ◇ (X3 ◇ (X4 ◇ X5))) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ (X4 ◇ X5)))))) = X2 := superpose eq8 eq30 -- superposition 30,8
  have eq5050 (X0 X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ X1)) ◇ (X3 ◇ (X4 ◇ X5))) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ (X4 ◇ X5)))) ◇ X0) = X2 := superpose eq8 eq112 -- superposition 112,8
  have eq5053 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((((X1 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ X1)) ◇ ((X3 ◇ X4) ◇ ((((X5 ◇ X5) ◇ X5) ◇ (X6 ◇ X3)) ◇ (X4 ◇ X6)))) ◇ (((X0 ◇ X0) ◇ X0) ◇ X5)) ◇ X0) = X2 := superpose eq24 eq112 -- superposition 112,24
  have eq5217 (X0 X1 X2 X5 : G) : ((((((X1 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ X1)) ◇ X5) ◇ (((X0 ◇ X0) ◇ X0) ◇ X5)) ◇ X0) = X2 := superpose eq6 eq5053 -- forward demodulation 5053,6
  have eq5234 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ (((((X2 ◇ X2) ◇ X2) ◇ (((X0 ◇ X0) ◇ X0) ◇ X2)) ◇ X3) ◇ (((X4 ◇ X4) ◇ X4) ◇ X3))) ◇ ((((X5 ◇ X5) ◇ X5) ◇ (X4 ◇ X1)) ◇ X0)) = X5 := superpose eq5217 eq6 -- superposition 6,5217
  have eq6287 (X0 X1 X2 X3 : G) : ((X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X0))) ◇ ((((X3 ◇ X3) ◇ X3) ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X1 ◇ X2)))) = X3 := superpose eq147 eq98 -- superposition 98,147
  have eq6288 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ X1)) ◇ ((((X3 ◇ X3) ◇ X3) ◇ (X0 ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ X2)) = X3 := superpose eq147 eq40 -- superposition 40,147
  have eq8190 (X0 X1 X2 X3 : G) : ((X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ X2))))) ◇ X0) = X1 := superpose eq6288 eq6 -- superposition 6,6288
  have eq8596 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X0)) ◇ (X2 ◇ ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ (X3 ◇ X3)) ◇ ((X2 ◇ X2) ◇ X2)))) = X1 := superpose eq8190 eq5050 -- superposition 5050,8190
  have eq12960 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ ((X3 ◇ X3) ◇ X3))) ◇ (((((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ ((X4 ◇ X4) ◇ X4))) ◇ X3) ◇ X2)) ◇ X0) = X4 := superpose eq5234 eq11 -- superposition 11,5234
  have eq13379 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X2) ◇ (X3 ◇ (((X4 ◇ X4) ◇ X4) ◇ ((((X3 ◇ X3) ◇ X3) ◇ (X1 ◇ ((X0 ◇ X0) ◇ X0))) ◇ X4)))) ◇ X0)) = X2 := superpose eq12960 eq8 -- superposition 8,12960
  have eq13998 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ ((((X2 ◇ X2) ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X3) ◇ (X0 ◇ X3)))) ◇ X1)) = X2 := superpose eq6 eq13379 -- superposition 13379,6
  have eq16564 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X3 ◇ X2))))) ◇ X0) = X3 := superpose eq13998 eq6 -- superposition 6,13998
  have eq17142 (X0 X1 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) := superpose eq2519 eq16564 -- superposition 16564,2519
  have eq17143 (X0 X1 X2 : G) : (X0 ◇ X2) = ((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X1 ◇ (X2 ◇ X2))) ◇ (X2 ◇ X1)) := superpose eq43 eq16564 -- superposition 16564,43
  have eq18566 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ X1)) := superpose eq17143 eq6 -- superposition 6,17143
  have eq19533 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X0))) = X1 := superpose eq18566 eq6 -- superposition 6,18566
  have eq20581 (X0 X1 : G) : ((X1 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X1 := superpose eq18566 eq19533 -- superposition 19533,18566
  have eq20600 (X0 X1 X2 : G) : ((X1 ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ X1))) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq19533 eq6287 -- superposition 6287,19533
  have eq20619 (X0 X1 X2 : G) : (((X1 ◇ X2) ◇ (X0 ◇ X2)) ◇ ((X1 ◇ X1) ◇ X0)) = X1 := superpose eq19533 eq10 -- superposition 10,19533
  have eq20624 (X0 X1 X2 : G) : (X0 ◇ X1) = (X0 ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ ((X1 ◇ X1) ◇ X1))) := superpose eq19533 eq8190 -- superposition 8190,19533
  have eq20638 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq20624 eq20600 -- forward demodulation 20600,20624
  have eq21465 (X0 X1 : G) : ((X1 ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) = X1 := superpose eq20581 eq20581 -- superposition 20581,20581
  have eq21500 (X0 X1 X2 : G) : ((X1 ◇ (X0 ◇ X2)) ◇ (((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X0)) = X1 := superpose eq20581 eq19533 -- superposition 19533,20581
  have eq21502 (X0 X1 : G) : (((X1 ◇ X1) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1)) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq20581 eq18566 -- superposition 18566,20581
  have eq21507 (X0 X1 : G) : (((X1 ◇ X1) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1)) = X0 := superpose eq20581 eq21502 -- forward demodulation 21502,20581
  have eq21509 (X0 X1 X2 : G) : ((X1 ◇ (X0 ◇ X2)) ◇ (X2 ◇ X0)) = X1 := superpose eq20638 eq21500 -- forward demodulation 21500,20638
  have eq21513 (X0 X1 : G) : ((X1 ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) = X1 := superpose eq20581 eq21465 -- forward demodulation 21465,20581
  have eq22302 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((X1 ◇ X1) ◇ X0) := superpose eq20638 eq20638 -- superposition 20638,20638
  have eq22339 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq20638 eq20581 -- superposition 20581,20638
  have eq22340 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := superpose eq20638 eq22339 -- forward demodulation 22339,20638
  have eq23219 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ X1)) ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0))) = X2 := superpose eq22340 eq8596 -- superposition 8596,22340
  have eq23229 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X1)) = (((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X2) := superpose eq22340 eq17142 -- superposition 17142,22340
  have eq23233 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq22340 eq7 -- superposition 7,22340
  have eq23267 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq21513 eq23229 -- forward demodulation 23229,21513
  have eq23272 (X0 X2 X3 : G) : (X2 ◇ ((X3 ◇ X3) ◇ (X0 ◇ X0))) = X2 := superpose eq21507 eq23219 -- forward demodulation 23219,21507
  have eq23300 (X2 X3 : G) : (X2 ◇ (X3 ◇ X3)) = X2 := superpose eq23267 eq23272 -- forward demodulation 23272,23267
  have eq24211 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X0))))) ◇ sK0) ◇ sK2) ◇ ((((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X0)))) ◇ sK2))) := superpose eq8190 eq23233 -- superposition 23233,8190
  have eq24212 (X0 : G) : sK0 ≠ (sK1 ◇ (((((((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ X0)) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ X0))) ◇ sK0) ◇ sK2) ◇ ((((sK1 ◇ sK1) ◇ sK1) ◇ (X0 ◇ X0)) ◇ sK2))) := superpose eq20624 eq24211 -- forward demodulation 24211,20624
  have eq24214 : sK0 ≠ (sK1 ◇ ((((((sK1 ◇ sK1) ◇ sK1) ◇ ((sK1 ◇ sK1) ◇ sK1)) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq23300 eq24212 -- forward demodulation 24212,23300
  have eq24216 : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq22302 eq24214 -- forward demodulation 24214,22302
  have eq25189 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq22340 eq24216 -- superposition 24216,22340
  have eq25197 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq22340 eq25189 -- superposition 25189,22340
  have eq26347 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X1)) := superpose eq22340 eq21509 -- superposition 21509,22340
  have eq26356 (X0 X1 X2 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X1 := superpose eq23300 eq21509 -- superposition 21509,23300
  have eq26527 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((X2 ◇ X2) ◇ X1) := superpose eq22302 eq22302 -- superposition 22302,22302
  have eq27567 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq20619 eq26356 -- superposition 26356,20619
  have eq27617 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ ((X2 ◇ X2) ◇ X3))) = ((X1 ◇ X3) ◇ X0) := superpose eq26356 eq27567 -- superposition 27567,26356
  have eq27662 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X1 ◇ X1) ◇ sK1))) := superpose eq27567 eq25197 -- superposition 25197,27567
  have eq27762 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ ((X2 ◇ X2) ◇ sK1))) := superpose eq26527 eq27662 -- superposition 27662,26527
  have eq27803 (X0 X1 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0)) := superpose eq27617 eq27762 -- forward demodulation 27762,27617
  have eq27809 (X0 X1 : G) : sK0 ≠ (sK0 ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq26347 eq27803 -- forward demodulation 27803,26347
  have eq27814 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq23267 eq27809 -- forward demodulation 27809,23267
  subsumption eq27814 eq23300

theorem Equation42323216_implies_Equation75621653 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation75621653 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation75646445_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation75646445 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X2)) ◇ (X2 ◇ X3)) = ((X1 ◇ X2) ◇ ((X0 ◇ (X4 ◇ X1)) ◇ (X2 ◇ X4))) := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X3) ◇ (X0 ◇ (X3 ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ (X3 ◇ X3)))))) = X1 := superpose eq6 eq6 -- superposition 6,6
  have eq78 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X1) ◇ ((X2 ◇ (X3 ◇ X0)) ◇ (X1 ◇ X3)))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq97 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X2 ◇ X0)) ◇ (X0 ◇ X2)) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq156 (X0 X1 X2 X3 : G) : ((X0 ◇ (X3 ◇ X1)) ◇ (X1 ◇ X3)) = ((X0 ◇ (X2 ◇ X1)) ◇ (X1 ◇ X2)) := superpose eq78 eq97 -- superposition 97,78
  have eq293 (X0 X1 X2 X3 : G) : (X3 ◇ X2) = ((X3 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1)) ◇ (X0 ◇ X2))) := superpose eq156 eq6 -- superposition 6,156
  have eq375 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X2) = ((X4 ◇ X1) ◇ ((X0 ◇ X1) ◇ (((X1 ◇ X2) ◇ (X3 ◇ X0)) ◇ (X1 ◇ X3)))) := superpose eq9 eq293 -- superposition 293,9
  have eq377 (X0 X1 X2 X3 : G) : (X3 ◇ X1) = ((X3 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) ◇ (X0 ◇ X2))) := superpose eq156 eq293 -- superposition 293,156
  have eq503 (X0 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) = X0 := superpose eq375 eq11 -- superposition 11,375
  have eq545 (X0 X1 : G) : ((X0 ◇ (X1 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X1)) = X0 := superpose eq503 eq97 -- superposition 97,503
  have eq598 (X0 X1 X2 : G) : ((X1 ◇ (((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) ◇ (X1 ◇ X2)) ◇ (X1 ◇ X1))) ◇ X0) = X1 := superpose eq6 eq545 -- superposition 545,6
  have eq746 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) := superpose eq503 eq377 -- superposition 377,503
  have eq1157 (X0 X1 : G) : ((X0 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X0))) ◇ (X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))) = X0 := superpose eq746 eq598 -- superposition 598,746
  have eq1256 (X0 X1 : G) : (X0 ◇ (X1 ◇ (X1 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) = X0 := superpose eq598 eq746 -- superposition 746,598
  have eq1277 (X0 X1 : G) : (X0 ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) ◇ (X0 ◇ X0))) = X0 := superpose eq1256 eq1157 -- forward demodulation 1157,1256
  have eq1366 (X0 X1 X2 X3 : G) : (X1 ◇ (X2 ◇ (X2 ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))))) = ((X1 ◇ X0) ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ X0)) ◇ (X0 ◇ X3))) := superpose eq1256 eq377 -- superposition 377,1256
  have eq1414 (X0 X1 X3 : G) : ((X1 ◇ X0) ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ X0)) ◇ (X0 ◇ X3))) = X1 := superpose eq1256 eq1366 -- forward demodulation 1366,1256
  have eq1514 (X0 X1 X2 : G) : (X1 ◇ ((X0 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2)))) = X1 := superpose eq9 eq1277 -- superposition 1277,9
  have eq1563 (X0 X1 X2 X3 : G) : ((X1 ◇ X0) ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ X0)) ◇ (X0 ◇ X3))) = (X1 ◇ ((((X0 ◇ X0) ◇ (X2 ◇ X0)) ◇ (X0 ◇ X2)) ◇ (X0 ◇ X0))) := superpose eq1277 eq377 -- superposition 377,1277
  have eq1575 (X0 X1 X2 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ (X2 ◇ X0)) ◇ (X0 ◇ X2)) ◇ (X0 ◇ X0))) = X1 := superpose eq1414 eq1563 -- forward demodulation 1563,1414
  have eq2236 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((X2 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X3 ◇ X2)) ◇ (X0 ◇ X3)))) = ((X1 ◇ X0) ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X4 ◇ X0)) ◇ (X0 ◇ X4))) := superpose eq1514 eq377 -- superposition 377,1514
  have eq2259 (X0 X1 X2 X3 : G) : (X1 ◇ ((X2 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X3 ◇ X2)) ◇ (X0 ◇ X3)))) = X1 := superpose eq1414 eq2236 -- forward demodulation 2236,1414
  have eq2368 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1)) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X2 ◇ X0)) ◇ (X0 ◇ X2)))) = X1 := superpose eq1575 eq97 -- superposition 97,1575
  have eq2378 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq1575 eq1277 -- superposition 1277,1575
  have eq2408 (X0 X1 X2 X3 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X1 ◇ X2)))) = ((X0 ◇ (X3 ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ X3)) := superpose eq1575 eq156 -- superposition 156,1575
  have eq2533 (X0 X1 X3 : G) : ((X0 ◇ (X3 ◇ (X1 ◇ X1))) ◇ ((X1 ◇ X1) ◇ X3)) = X0 := superpose eq2259 eq2408 -- forward demodulation 2408,2259
  have eq2548 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq2259 eq2378 -- forward demodulation 2378,2259
  have eq2554 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1)) = X1 := superpose eq2259 eq2368 -- forward demodulation 2368,2259
  have eq2654 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0)) ◇ ((X2 ◇ X2) ◇ X1)) = (X0 ◇ ((X2 ◇ X2) ◇ X1)) := superpose eq97 eq2533 -- superposition 2533,97
  have eq2731 (X0 X1 : G) : (X0 ◇ (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ (X1 ◇ X1))) = X0 := superpose eq2533 eq1256 -- superposition 1256,2533
  have eq2794 (X0 X1 : G) : (X0 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) = X0 := superpose eq2548 eq2731 -- forward demodulation 2731,2548
  have eq2826 (X0 X1 X2 : G) : ((X2 ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ ((X0 ◇ X0) ◇ X2))) = X1 := superpose eq2794 eq6 -- superposition 6,2794
  have eq2882 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq2794 eq1256 -- superposition 1256,2794
  have eq2883 (X0 X1 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq2794 eq746 -- superposition 746,2794
  have eq2914 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0)) ◇ X0) = X1 := superpose eq2794 eq97 -- superposition 97,2794
  have eq2968 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ X1) := superpose eq2794 eq598 -- superposition 598,2794
  have eq2986 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X2))) ◇ X1) := superpose eq2794 eq2968 -- forward demodulation 2968,2794
  have eq3020 (X0 X1 X2 : G) : ((X1 ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0)) ◇ X0) = X1 := superpose eq2654 eq2914 -- forward demodulation 2914,2654
  have eq3083 (X0 X1 X2 : G) : ((X2 ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X2))) = X1 := superpose eq2883 eq2826 -- forward demodulation 2826,2883
  have eq3102 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1)) ◇ X1) := superpose eq2533 eq2986 -- forward demodulation 2986,2533
  have eq3125 (X0 X1 X2 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X1 := superpose eq2883 eq3020 -- forward demodulation 3020,2883
  have eq3151 (X0 X1 X2 : G) : (X2 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X2))) = X1 := superpose eq2882 eq3083 -- forward demodulation 3083,2882
  have eq3157 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq2554 eq3102 -- forward demodulation 3102,2554
  have eq3174 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq2883 eq3157 -- forward demodulation 3157,2883
  have eq3288 (X0 X1 X2 X3 : G) : ((X1 ◇ (X3 ◇ X0)) ◇ (X0 ◇ X3)) = ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) := superpose eq2882 eq156 -- superposition 156,2882
  have eq3395 (X0 X1 X3 : G) : ((X1 ◇ (X3 ◇ X0)) ◇ (X0 ◇ X3)) = X1 := superpose eq3125 eq3288 -- forward demodulation 3288,3125
  have eq3676 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq3174 eq7 -- superposition 7,3174
  have eq3738 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = ((X1 ◇ X3) ◇ ((((X0 ◇ X0) ◇ (X3 ◇ X2)) ◇ (X4 ◇ X3)) ◇ (X3 ◇ X4))) := superpose eq3174 eq377 -- superposition 377,3174
  have eq3768 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ (X3 ◇ X2)) ◇ (X2 ◇ X3)) = ((X0 ◇ X0) ◇ (X2 ◇ X1)) := superpose eq3174 eq156 -- superposition 156,3174
  have eq3775 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X1)) := superpose eq3395 eq3768 -- forward demodulation 3768,3395
  have eq3795 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = ((X1 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X3 ◇ X2))) := superpose eq3395 eq3738 -- forward demodulation 3738,3395
  have eq3981 (X1 X2 X3 : G) : (X1 ◇ X2) = ((X1 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq3775 eq3795 -- forward demodulation 3795,3775
  have eq4057 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ sK1) ◇ sK2))) := superpose eq1256 eq3676 -- superposition 3676,1256
  have eq4064 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ sK0) ◇ ((X0 ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ sK1))) := superpose eq3981 eq4057 -- forward demodulation 4057,3981
  have eq4066 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq2794 eq4064 -- forward demodulation 4064,2794
  have eq4068 : sK0 ≠ sK0 := superpose eq3151 eq4066 -- forward demodulation 4066,3151
  subsumption eq4068 rfl

theorem Equation42323216_implies_Equation75646445 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation75646445 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation75667496_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation75667496 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X0) ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ ((((X4 ◇ X4) ◇ X5) ◇ (X4 ◇ (X1 ◇ X2))) ◇ (((((X3 ◇ X3) ◇ X0) ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3)) ◇ X4))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : ((((X4 ◇ X4) ◇ X0) ◇ (X4 ◇ X3)) ◇ (X3 ◇ X4)) = ((X1 ◇ X2) ◇ ((X0 ◇ (X3 ◇ X1)) ◇ (X2 ◇ X3))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4) ◇ (((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X5) ◇ X0) ◇ (X4 ◇ (X2 ◇ X3)))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq37 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ ((X0 ◇ X1) ◇ ((X2 ◇ (X3 ◇ X0)) ◇ (X1 ◇ X3)))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq43 (X0 X1 X2 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq74 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ ((((X4 ◇ X4) ◇ X5) ◇ (X4 ◇ (X3 ◇ X3))) ◇ (((X0 ◇ X1) ◇ ((X2 ◇ (X3 ◇ X0)) ◇ (X1 ◇ X3))) ◇ X4))) = X5 := superpose eq9 eq8 -- superposition 8,9
  have eq233 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ X0) = ((((((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X4)) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)) ◇ X4) ◇ X0) := superpose eq43 eq10 -- superposition 10,43
  have eq821 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ ((X4 ◇ X5) ◇ (X0 ◇ X1))) ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)) = ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)))) := superpose eq233 eq37 -- superposition 37,233
  have eq873 (X0 X1 X2 X3 X4 X5 X6 : G) : (((((X4 ◇ X4) ◇ ((X5 ◇ X6) ◇ X0)) ◇ (X4 ◇ X5)) ◇ (X6 ◇ X4)) ◇ X0) = ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ (X3 ◇ X1)))) := superpose eq233 eq37 -- superposition 37,233
  have eq875 (X0 X4 X5 X6 : G) : (X0 ◇ X0) = (((((X4 ◇ X4) ◇ ((X5 ◇ X6) ◇ X0)) ◇ (X4 ◇ X5)) ◇ (X6 ◇ X4)) ◇ X0) := superpose eq37 eq873 -- forward demodulation 873,37
  have eq906 (X0 X1 X3 X4 X5 : G) : (X0 ◇ X1) = ((((X3 ◇ X3) ◇ ((X4 ◇ X5) ◇ (X0 ◇ X1))) ◇ (X3 ◇ X4)) ◇ (X5 ◇ X3)) := superpose eq37 eq821 -- forward demodulation 821,37
  have eq1432 (X0 X6 X7 X8 : G) : ((((X6 ◇ X6) ◇ ((X7 ◇ X8) ◇ X0)) ◇ (X6 ◇ X7)) ◇ (X8 ◇ X6)) = X0 := superpose eq74 eq906 -- superposition 906,74
  have eq1452 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ (X1 ◇ ((X2 ◇ X2) ◇ X0))) ◇ ((X2 ◇ X1) ◇ X1)) := superpose eq6 eq906 -- superposition 906,6
  have eq2534 (X0 X1 : G) : ((X1 ◇ X0) ◇ (X0 ◇ X1)) = ((X0 ◇ X1) ◇ (((X0 ◇ X1) ◇ (X1 ◇ X0)) ◇ (X1 ◇ X0))) := superpose eq37 eq1452 -- superposition 1452,37
  have eq2974 (X0 : G) : (X0 ◇ X0) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq2534 eq43 -- superposition 43,2534
  have eq2986 (X0 X1 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) = (X1 ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X2 ◇ X2))) ◇ (((X3 ◇ X4) ◇ ((X1 ◇ (X2 ◇ X3)) ◇ (X4 ◇ X2))) ◇ X0))) := superpose eq2534 eq74 -- superposition 74,2534
  have eq3085 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq74 eq2986 -- forward demodulation 2986,74
  have eq4070 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X0))) := superpose eq3085 eq6 -- superposition 6,3085
  have eq5131 (X0 X1 : G) : (X0 ◇ (X0 ◇ X0)) = ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X0 ◇ X0)))) := superpose eq2974 eq6 -- superposition 6,2974
  have eq5576 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = ((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq2534 eq5131 -- superposition 5131,2534
  have eq5581 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = ((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq4070 eq5131 -- superposition 5131,4070
  have eq5600 (X0 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) = (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq5131 eq1452 -- superposition 1452,5131
  have eq5621 (X0 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) = ((X0 ◇ X0) ◇ ((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq4070 eq5600 -- forward demodulation 5600,4070
  have eq5630 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0))) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) := superpose eq5576 eq5621 -- forward demodulation 5621,5576
  have eq6255 (X0 X1 : G) : (X0 ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ ((X0 ◇ X1) ◇ ((X0 ◇ (X0 ◇ X0)) ◇ (X1 ◇ X0)))) := superpose eq5581 eq37 -- superposition 37,5581
  have eq6278 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq37 eq6255 -- forward demodulation 6255,37
  have eq6956 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X1)) = ((((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) ◇ (X1 ◇ X2)) := superpose eq6278 eq1432 -- superposition 1432,6278
  have eq6969 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq6278 eq5131 -- superposition 5131,6278
  have eq6977 (X0 X1 X2 : G) : (X0 ◇ ((((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1))) = X2 := superpose eq6278 eq6 -- superposition 6,6278
  have eq7026 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X2)) ◇ (X1 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1)) = X2 := superpose eq6278 eq1432 -- superposition 1432,6278
  have eq7032 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) := superpose eq6278 eq4070 -- superposition 4070,6278
  have eq7035 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0)))) := superpose eq5630 eq7032 -- forward demodulation 7032,5630
  have eq7047 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq6278 eq7035 -- forward demodulation 7035,6278
  have eq7537 (X0 X1 : G) : (X1 ◇ X0) = ((((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0)) ◇ ((X0 ◇ X1) ◇ X1)) := superpose eq6969 eq1452 -- superposition 1452,6969
  have eq7580 (X0 : G) : (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = ((((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0)) := superpose eq6969 eq4070 -- superposition 4070,6969
  have eq7583 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) := superpose eq7047 eq7580 -- forward demodulation 7580,7047
  have eq7602 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0)))) := superpose eq5630 eq7583 -- forward demodulation 7583,5630
  have eq7606 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq6278 eq7602 -- forward demodulation 7602,6278
  have eq7607 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq7537 eq7606 -- forward demodulation 7606,7537
  have eq10021 (X0 X1 : G) : (X0 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0)))) = (X0 ◇ ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X0)))) := superpose eq1452 eq6977 -- superposition 6977,1452
  have eq10045 (X0 X1 : G) : (X0 ◇ (X0 ◇ X0)) = (X0 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0)))) := superpose eq4070 eq10021 -- forward demodulation 10021,4070
  have eq10057 (X0 X1 : G) : (X0 ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0)))) = X0 := superpose eq6278 eq10045 -- forward demodulation 10045,6278
  have eq10335 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) = ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X0))) := superpose eq1452 eq7026 -- superposition 7026,1452
  have eq10351 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) := superpose eq4070 eq10335 -- forward demodulation 10335,4070
  have eq10374 (X0 X1 : G) : (X1 ◇ X0) = (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X1)) := superpose eq10351 eq1432 -- superposition 1432,10351
  have eq10375 (X0 X1 : G) : ((X1 ◇ X0) ◇ (X1 ◇ X0)) = ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) := superpose eq10351 eq875 -- superposition 875,10351
  have eq10403 (X0 X1 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X1 ◇ X0) ◇ (X1 ◇ X0)) := superpose eq6956 eq10375 -- forward demodulation 10375,6956
  have eq10404 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X0) ◇ (X1 ◇ X0)) := superpose eq7607 eq10403 -- forward demodulation 10403,7607
  have eq10438 (X0 X1 : G) : (X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X1 := superpose eq10404 eq10057 -- superposition 10057,10404
  have eq10439 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq10404 eq10351 -- superposition 10351,10404
  have eq10443 (X0 X1 X2 : G) : (X0 ◇ X2) = ((((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X0)) ◇ (X2 ◇ X1)) := superpose eq10404 eq1432 -- superposition 1432,10404
  have eq10506 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ X1)) := superpose eq10374 eq10443 -- forward demodulation 10443,10374
  have eq10508 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq10404 eq10439 -- forward demodulation 10439,10404
  have eq10509 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq10404 eq10438 -- forward demodulation 10438,10404
  have eq10703 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq10508 eq7 -- superposition 7,10508
  have eq10730 (X0 X1 X2 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X2) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1))) = X2 := superpose eq10508 eq6977 -- superposition 6977,10508
  have eq10830 (X0 X1 X2 : G) : (X1 ◇ (((X0 ◇ X0) ◇ X2) ◇ ((X0 ◇ X0) ◇ X1))) = X2 := superpose eq10509 eq10730 -- forward demodulation 10730,10509
  have eq10843 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq10506 eq10703 -- forward demodulation 10703,10506
  subsumption eq10843 eq10830

theorem Equation42323216_implies_Equation75667496 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation75667496 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation73231955_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation73231955
#print axioms HNAllLaws.Equation42323216_implies_Equation73287395
#print axioms HNAllLaws.Equation42323216_implies_Equation73290663
#print axioms HNAllLaws.Equation73294472_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation73294472
#print axioms HNAllLaws.Equation42323216_implies_Equation73298835
#print axioms HNAllLaws.Equation42323216_implies_Equation73299635
#print axioms HNAllLaws.Equation42323216_implies_Equation73300470
#print axioms HNAllLaws.Equation75621653_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation75621653
#print axioms HNAllLaws.Equation75646445_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation75646445
#print axioms HNAllLaws.Equation75667496_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation75667496
