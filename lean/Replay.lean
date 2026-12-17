import equational_theories.Superposition
import equational_theories.Equations.All
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.ByContra

namespace HNAllLaws.Replay

@[equational_result]
theorem Equation42323216_implies_Equation11 (G : Type*) [Magma G] (h : Equation42323216 G) : Equation11 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, nh⟩ := nh
  have eq6 (X0 X1 X2 : G) : (X1 ◇ ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK0 ◇ (sK1 ◇ sK1)) := mod_symm nh
  have eq9 (X0 X1 X2 X3 : G) : (X1 ◇ (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ ((((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0) ◇ X3) ◇ (((((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X3))))) = X2 := superpose eq6 eq6 -- superposition 6,6
  have eq64 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq6 eq9 -- superposition 9,6
  have eq141 : sK0 ≠ sK0 := superpose eq64 eq7 -- superposition 7,64
  subsumption eq141 rfl

end HNAllLaws.Replay

#print axioms HNAllLaws.Replay.Equation42323216_implies_Equation11
