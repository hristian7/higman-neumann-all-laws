import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation42302946_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation42302946 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X3) ◇ (((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X3))))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq14 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq6 eq8 -- superposition 8,6
  have eq33 (X0 X1 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X0) ◇ X0))) = X1 := superpose eq14 eq8 -- superposition 8,14
  have eq146 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ X1))) := superpose eq14 eq33 -- superposition 33,14
  have eq148 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = X1 := superpose eq14 eq33 -- superposition 33,14
  have eq157 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)) = X1 := superpose eq14 eq148 -- forward demodulation 148,14
  have eq159 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1))) := superpose eq14 eq146 -- forward demodulation 146,14
  have eq161 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := superpose eq157 eq159 -- forward demodulation 159,157
  have eq352 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq161 eq7 -- superposition 7,161
  have eq353 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X0 ◇ X0) ◇ X2) ◇ X3) ◇ (((X1 ◇ X1) ◇ X1) ◇ X3))) = X2 := superpose eq161 eq6 -- superposition 6,161
  have eq1032 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((X1 ◇ X1) ◇ X0) := superpose eq157 eq157 -- superposition 157,157
  have eq1948 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := superpose eq1032 eq352 -- superposition 352,1032
  subsumption eq1948 eq353

theorem Equation42323216_implies_Equation42302946 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation42302946 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323122_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation42323122 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 : G) : (X1 ◇ ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ (((X2 ◇ X2) ◇ X1) ◇ ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0) ◇ X3) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3))))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq24 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq6 eq9 -- superposition 9,6
  have eq131 (X0 X1 : G) : (X1 ◇ (((X1 ◇ X1) ◇ X0) ◇ ((X0 ◇ X0) ◇ X1))) = X0 := superpose eq24 eq9 -- superposition 9,24
  have eq418 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq24 eq131 -- superposition 131,24
  have eq459 (X0 X1 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) = X0 := superpose eq24 eq418 -- forward demodulation 418,24
  have eq489 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0)) = X0 := superpose eq24 eq459 -- forward demodulation 459,24
  have eq1170 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq24 eq489 -- superposition 489,24
  have eq1239 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq24 eq1170 -- forward demodulation 1170,24
  have eq2026 (X0 X1 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0))) = X1 := superpose eq1239 eq131 -- superposition 131,1239
  have eq2028 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1239 eq7 -- superposition 7,1239
  have eq2030 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ X3))) = X2 := superpose eq1239 eq6 -- superposition 6,1239
  have eq2065 (X0 X1 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq24 eq2026 -- forward demodulation 2026,24
  have eq3854 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = ((X0 ◇ X0) ◇ X0) := superpose eq2065 eq489 -- superposition 489,2065
  have eq5795 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq3854 eq2028 -- superposition 2028,3854
  subsumption eq5795 eq2030

theorem Equation42323216_implies_Equation42323122 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation42323122 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_iff_Equation42323216 (G : Type*) [Magma G] : Equation42323216 G ↔ Equation42323216 G := Iff.rfl

theorem Equation42323432_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation42323432 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq12 : sK0 ≠ sK0 := superpose eq6 eq7 -- superposition 7,6
  subsumption eq12 rfl

theorem Equation42323216_implies_Equation42323432 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation42323432 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42358580_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation42358580 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ X0) ◇ X3) ◇ (((X4 ◇ X4) ◇ (X2 ◇ X2)) ◇ X3)) = (X1 ◇ ((X0 ◇ X2) ◇ (((X5 ◇ X5) ◇ X1) ◇ X2))) := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (((((X1 ◇ X1) ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ X1)) ◇ ((((X4 ◇ X4) ◇ X5) ◇ X4) ◇ (X0 ◇ X4))) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((((((((X2 ◇ X2) ◇ X0) ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ X2)) ◇ ((((X2 ◇ X2) ◇ X0) ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ X2))) ◇ X5) ◇ ((((X2 ◇ X2) ◇ X0) ◇ X2) ◇ (((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X1)) ◇ X2))) ◇ X0)) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq17 (X0 X1 X2 X3 X4 X5 : G) : (X4 ◇ ((X2 ◇ (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ X3)) ◇ (((X5 ◇ X5) ◇ X4) ◇ (((X3 ◇ X3) ◇ (X0 ◇ X0)) ◇ X3)))) = ((((X1 ◇ X1) ◇ X2) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq6 eq8 -- superposition 8,6
  have eq22 (X0 X1 X2 X3 X6 X7 : G) : (X0 ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) = (X6 ◇ ((X1 ◇ X2) ◇ (((X7 ◇ X7) ◇ X6) ◇ X2))) := superpose eq8 eq8 -- superposition 8,8
  have eq43 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0) ◇ (((X3 ◇ X3) ◇ (X1 ◇ X1)) ◇ X0)) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq61 (X0 X1 X2 X3 X6 X7 : G) : ((X0 ◇ ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ X2))) ◇ ((((X6 ◇ X6) ◇ X7) ◇ X6) ◇ (X1 ◇ X6))) = X7 := superpose eq8 eq9 -- superposition 9,8
  have eq78 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X4) ◇ ((((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X3))) ◇ (((X5 ◇ X5) ◇ X2) ◇ ((((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) ◇ X3) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X3))))) = X4 := superpose eq9 eq6 -- superposition 6,9
  have eq79 (X0 X1 X2 X3 X4 : G) : (X2 ◇ ((((X3 ◇ X3) ◇ X4) ◇ X3) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ X2) ◇ X3))) = X4 := superpose eq9 eq6 -- superposition 6,9
  have eq82 (X0 X1 X2 X3 X5 X6 X7 : G) : ((((X2 ◇ X2) ◇ X3) ◇ X2) ◇ ((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (X5 ◇ X5)) ◇ X2)) = (X6 ◇ ((X3 ◇ X5) ◇ (((X7 ◇ X7) ◇ X6) ◇ X5))) := superpose eq9 eq8 -- superposition 8,9
  have eq137 (X0 X1 X2 X3 X4 X5 X7 : G) : (((((X1 ◇ X1) ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ ((((((((X3 ◇ X3) ◇ X4) ◇ X3) ◇ (((X5 ◇ X5) ◇ X0) ◇ X3)) ◇ ((((X3 ◇ X3) ◇ X4) ◇ X3) ◇ (((X5 ◇ X5) ◇ X0) ◇ X3))) ◇ X7) ◇ ((((X3 ◇ X3) ◇ X4) ◇ X3) ◇ (((X5 ◇ X5) ◇ X0) ◇ X3))) ◇ X4)) = X7 := superpose eq9 eq10 -- superposition 10,9
  have eq198 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ X0) = (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ X3))) ◇ X1) ◇ (((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ X1)) ◇ X0) := superpose eq43 eq9 -- superposition 9,43
  have eq479 (X0 X1 : G) : sK0 ≠ (X0 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ X0) ◇ sK2))) := superpose eq22 eq7 -- superposition 7,22
  have eq578 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X3) ◇ X0) = ((X1 ◇ ((((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ X4) ◇ (((X5 ◇ X5) ◇ X1) ◇ X4))) ◇ X0) := superpose eq43 eq61 -- superposition 61,43
  have eq4918 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X4 ◇ (((X1 ◇ X1) ◇ (((X5 ◇ X5) ◇ (X6 ◇ X6)) ◇ X5)) ◇ (((X7 ◇ X7) ◇ X4) ◇ (((X5 ◇ X5) ◇ (X6 ◇ X6)) ◇ X5)))) = ((X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X0) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ X2)))) ◇ ((X6 ◇ X6) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) := superpose eq17 eq17 -- superposition 17,17
  have eq5294 (X1 X4 X5 X6 X7 : G) : (X4 ◇ (((X1 ◇ X1) ◇ (((X5 ◇ X5) ◇ (X6 ◇ X6)) ◇ X5)) ◇ (((X7 ◇ X7) ◇ X4) ◇ (((X5 ◇ X5) ◇ (X6 ◇ X6)) ◇ X5)))) = ((X1 ◇ X1) ◇ ((X6 ◇ X6) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) := superpose eq578 eq4918 -- forward demodulation 4918,578
  have eq26261 (X0 X1 X2 X3 X4 : G) : (X0 ◇ X0) = (X3 ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X2)) ◇ (((X4 ◇ X4) ◇ X3) ◇ (((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ X2)))) := superpose eq137 eq82 -- superposition 82,137
  have eq26263 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = (((((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ X1) ◇ (((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ X1)) ◇ (X0 ◇ X0)) := superpose eq137 eq79 -- superposition 79,137
  have eq26473 (X0 X2 : G) : (X2 ◇ X2) = ((X2 ◇ X2) ◇ (X0 ◇ X0)) := superpose eq198 eq26263 -- forward demodulation 26263,198
  have eq26474 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) := superpose eq5294 eq26261 -- forward demodulation 26261,5294
  have eq26476 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq26473 eq26474 -- forward demodulation 26474,26473
  have eq106482 (X0 : G) : sK0 ≠ (sK0 ◇ (X0 ◇ X0)) := superpose eq26476 eq479 -- superposition 479,26476
  have eq107344 : sK0 ≠ sK0 := superpose eq78 eq106482 -- superposition 106482,78
  subsumption eq107344 rfl

theorem Equation42323216_implies_Equation42358580 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation42358580 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42358644_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation42358644 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (X0 ◇ (((X3 ◇ X3) ◇ X1) ◇ ((((X4 ◇ X4) ◇ X0) ◇ X5) ◇ (((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X5))))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq24 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq6 eq9 -- superposition 9,6
  have eq113 (X0 X1 X2 : G) : (X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ X0) ◇ X1))) = X0 := superpose eq24 eq9 -- superposition 9,24
  have eq309 (X0 X1 X2 : G) : (X0 ◇ X0) = (X1 ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq24 eq113 -- superposition 113,24
  have eq314 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq24 eq113 -- superposition 113,24
  have eq364 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq24 eq314 -- forward demodulation 314,24
  have eq368 (X0 X1 X2 : G) : (X0 ◇ X0) = (X1 ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq24 eq309 -- forward demodulation 309,24
  have eq391 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := superpose eq364 eq368 -- forward demodulation 368,364
  have eq767 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq391 eq7 -- superposition 7,391
  have eq769 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ X4) ◇ (((X0 ◇ X0) ◇ X1) ◇ X4))) = X3 := superpose eq391 eq6 -- superposition 6,391
  subsumption eq767 eq769

theorem Equation42323216_implies_Equation42358644 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation42358644 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42358811_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation42358811 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ X3) ◇ (((X1 ◇ X1) ◇ X1) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq11 : sK0 ≠ sK0 := superpose eq6 eq7 -- superposition 7,6
  subsumption eq11 rfl

theorem Equation42323216_implies_Equation42358811 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation42358811 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42358978_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation42358978 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ X3) ◇ (((X2 ◇ X2) ◇ X1) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq12 : sK0 ≠ sK0 := superpose eq6 eq7 -- superposition 7,6
  subsumption eq12 rfl

theorem Equation42323216_implies_Equation42358978 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation42358978 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42359145_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation42359145 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ X3) ◇ (((X3 ◇ X3) ◇ X1) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X3 ◇ X3) ◇ X0) ◇ X4) ◇ (((X4 ◇ X4) ◇ (X2 ◇ X2)) ◇ X4)) = (X1 ◇ ((X0 ◇ X5) ◇ (((X5 ◇ X5) ◇ X1) ◇ X5))) := superpose eq6 eq6 -- superposition 6,6
  have eq33 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X0 ◇ ((X1 ◇ X2) ◇ (((X2 ◇ X2) ◇ X0) ◇ X2)))) = X1 := superpose eq8 eq6 -- superposition 6,8
  have eq118 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X0) = ((X3 ◇ X3) ◇ X0) := superpose eq6 eq33 -- superposition 33,6
  have eq279 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq118 eq7 -- superposition 7,118
  have eq301 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ X4) ◇ (((X0 ◇ X0) ◇ X1) ◇ X4))) = X3 := superpose eq118 eq6 -- superposition 6,118
  subsumption eq279 eq301

theorem Equation42323216_implies_Equation42359145 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation42359145 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42359357_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation42359357 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ X3) ◇ (((X4 ◇ X4) ◇ X1) ◇ X3))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq12 : sK0 ≠ sK0 := superpose eq6 eq7 -- superposition 7,6
  subsumption eq12 rfl

theorem Equation42323216_implies_Equation42359357 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation42359357 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation42302946_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation42302946
#print axioms HNAllLaws.Equation42323122_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation42323122
#print axioms HNAllLaws.Equation42323216_iff_Equation42323216
#print axioms HNAllLaws.Equation42323432_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation42323432
#print axioms HNAllLaws.Equation42358580_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation42358580
#print axioms HNAllLaws.Equation42358644_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation42358644
#print axioms HNAllLaws.Equation42358811_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation42358811
#print axioms HNAllLaws.Equation42358978_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation42358978
#print axioms HNAllLaws.Equation42359145_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation42359145
#print axioms HNAllLaws.Equation42359357_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation42359357
