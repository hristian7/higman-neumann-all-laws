import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward
import Mathlib.Data.Fintype.Card

namespace HNAllLaws

theorem Equation67953597_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation67953597 G) : Equation42323216 G := by
  have ontoSquare (y : G) : Function.Surjective (fun t => (y ◇ y) ◇ t) :=
    fun a => ⟨_, (h a y y).symm⟩
  have injSquare (y : G) : Function.Injective (fun t => (y ◇ y) ◇ t) :=
    Finite.injective_iff_surjective.mpr (ontoSquare y)
  have ontoRow (y : G) : Function.Surjective (y ◇ ·) := by
    intro a
    exact ⟨_, (injSquare y (h ((y ◇ y) ◇ a) y y)).symm⟩
  have h40 : Equation40 G := by
    intro a b
    obtain ⟨p, hp⟩ := ontoRow a a
    obtain ⟨q, hq⟩ := ontoRow a b
    obtain ⟨y, hy⟩ := ontoRow (a ◇ a) a
    have outer := (h a y p).symm.trans (h a y q)
    have inner := (Finite.injective_iff_surjective.mpr (ontoRow y)) (injSquare y outer)
    simpa only [hy, hp, hq] using inner
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq19 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X3) ◇ (((X2 ◇ X2) ◇ X1) ◇ X3)))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq21 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq24 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X2 ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ X3)))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq34 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3)))) = X3 := superpose eq8 eq19 -- superposition 19,8
  have eq61 (X0 X1 X2 X3 : G) : (X2 ◇ ((X0 ◇ X3) ◇ (((X0 ◇ X0) ◇ X2) ◇ X3))) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq19 eq21 -- superposition 21,19
  have eq97 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ X1) = ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ X0))) := superpose eq8 eq24 -- superposition 24,8
  have eq178 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ (sK0 ◇ (X0 ◇ X0))) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq97 eq15 -- superposition 15,97
  have eq634 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X1)))))) = X0 := superpose eq97 eq34 -- superposition 34,97
  have eq12859 (X0 X1 : G) : sK0 ≠ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ ((sK0 ◇ sK0) ◇ (sK0 ◇ (X1 ◇ X1)))))) := superpose eq61 eq178 -- superposition 178,61
  subsumption eq12859 eq634

theorem Equation42323216_implies_Equation67953597 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation67953597 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation67953597_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation67953597
