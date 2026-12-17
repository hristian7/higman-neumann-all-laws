import equational_theories.HNAllLaws.Batch12
import equational_theories.HNAllLaws.Recovery02

namespace HNAllLaws.Middle

theorem hnOf73290663OfSquares {G : Type*} [Magma G]
    (h : Equation73290663 G) (sq : Equation40 G) : Equation42323216 G := by
  apply Equation73300470_implies_Equation42323216 G
  intro x y z w u
  simpa only [sq z y] using h x z w u

theorem hnOf105881506OfSquares {G : Type*} [Magma G]
    (h : Equation105881506 G) (sq : Equation40 G) : Equation42323216 G := by
  apply Equation105882220_implies_Equation42323216 G
  intro x y z w u
  have original := h x y z w
  rw [sq x u] at original
  exact original

end HNAllLaws.Middle

#print axioms HNAllLaws.Middle.hnOf73290663OfSquares
#print axioms HNAllLaws.Middle.hnOf105881506OfSquares
