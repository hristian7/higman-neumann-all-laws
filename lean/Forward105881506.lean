import equational_theories.HNAllLaws.SquareChains
import equational_theories.Superposition

namespace HNAllLaws

private theorem certificate105881506 {G : Type*} [Magma G] (h : Equation105881506 G)
    (sq : G → G) (hsq : ∀ x, sq x = x ◇ x) : ∀ x y, sq x = sq y := by
  have p2 : ∀ (x : G), (sq x) = (x ◇ x) := hsq
  have p3 : ∀ (x : G), (x ◇ x) = (sq x) := by intro x; symm; apply p2
  have p4 : ∀ (x y z u : G), x = ((((y ◇ y) ◇ (z ◇ x)) ◇ u) ◇ (((x ◇ x) ◇ z) ◇ u)) := h
  have p5 : ∀ (x y z u : G), x = ((((sq y) ◇ (z ◇ x)) ◇ u) ◇ (((x ◇ x) ◇ z) ◇ u)) := by intro x y z u; exact superpose p3 p4
  have p6 : ∀ (x y z u : G), x = ((((sq y) ◇ (z ◇ x)) ◇ u) ◇ (((sq x) ◇ z) ◇ u)) := by intro x y z u; exact superpose p3 p5
  have p7 : ∀ (x y z u : G), ((((sq x) ◇ (y ◇ z)) ◇ u) ◇ (((sq z) ◇ y) ◇ u)) = z := by intro x y z u; symm; apply p6
  have p11 : ∀ (x y z : G), ((((sq x) ◇ (sq y)) ◇ z) ◇ (((sq y) ◇ y) ◇ z)) = y := by intro x y z; exact superpose p3 p7
  have p12 : ∀ (x y : G), (((sq (sq x)) ◇ y) ◇ (((sq x) ◇ x) ◇ y)) = x := by intro x y; exact superpose p3 p11
  have p13 : ∀ (x : G), (((sq (sq x)) ◇ ((sq x) ◇ x)) ◇ (sq ((sq x) ◇ x))) = x := by intro x; exact superpose p3 p12
  have p14 : ∀ (x y : G), (x ◇ (((sq y) ◇ y) ◇ (((sq x) ◇ x) ◇ (sq y)))) = y := by intro x y; exact superpose p12 p11
  have p15 : ∀ (x : G), (x ◇ (((sq x) ◇ (sq x)) ◇ (sq ((sq x) ◇ x)))) = x := by intro x; exact superpose p13 p7
  have p16 : ∀ (x : G), (x ◇ ((sq (sq x)) ◇ (sq ((sq x) ◇ x)))) = x := by intro x; exact superpose p3 p15
  have p17 : ∀ (x y z : G), ((((sq x) ◇ y) ◇ z) ◇ (((sq ((sq (sq y)) ◇ (sq ((sq y) ◇ y)))) ◇ y) ◇ z)) = ((sq (sq y)) ◇ (sq ((sq y) ◇ y))) := by intro x y z; exact superpose p16 p7
  have p18 : ∀ (x y : G), ((sq (sq x)) ◇ (sq ((sq x) ◇ x))) = (sq (((sq ((sq (sq x)) ◇ (sq ((sq x) ◇ x)))) ◇ x) ◇ y)) := by intro x y; exact superpose p17 p3
  have p19 : ∀ (x y : G), (sq (((sq ((sq (sq x)) ◇ (sq ((sq x) ◇ x)))) ◇ x) ◇ y)) = ((sq (sq x)) ◇ (sq ((sq x) ◇ x))) := by intro x y; symm; apply p18
  have p20 : ∀ (x y : G), (sq x) = ((sq (sq y)) ◇ (sq ((sq y) ◇ y))) := by intro x y; exact superpose p14 p19
  intro a b
  exact (p20 a a).trans (p20 b a).symm

theorem Equation105881506_implies_Equation42323216 (G : Type*) [Magma G]
    (h : Equation105881506 G) : Equation42323216 G :=
  Middle.hnOf105881506OfSquares h (certificate105881506 h (fun x => x ◇ x) (fun _ => rfl))

end HNAllLaws

#print axioms HNAllLaws.Equation105881506_implies_Equation42323216
