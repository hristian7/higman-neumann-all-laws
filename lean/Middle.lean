import equational_theories.HNAllLaws.Laws
import Mathlib.Data.Fintype.Card

namespace HNAllLaws.Middle

variable {G : Type*} [Magma G]

theorem rightInjective71557731 (h : Equation71557731 G) (a : G) :
    Function.Injective (fun x : G => x ◇ a) := by
  obtain ⟨y, z, rfl⟩ : ∃ y z : G, y ◇ z = a := ⟨_, _, (h a a a a).symm⟩
  intro u v huv
  exact (h u y z z).trans
    ((congrArg (fun t => (y ◇ y) ◇ ((z ◇ z) ◇ (t ◇ (z ◇ y)))) huv).trans
      (h v y z z).symm)

theorem squareRowSurjective71557731 (h : Equation71557731 G) (y : G) :
    Function.Surjective (fun x : G => (y ◇ y) ◇ x) :=
  fun x => ⟨_, (h x y y y).symm⟩

theorem rightInjective73290663 (h : Equation73290663 G) (a : G) :
    Function.Injective (fun x : G => x ◇ a) := by
  obtain ⟨z, y, rfl⟩ : ∃ z y : G, z ◇ y = a := ⟨_, _, (h a a a a).symm⟩
  intro u v huv
  exact (h u y z y).trans
    ((congrArg (fun t => (y ◇ y) ◇ (((y ◇ z) ◇ y) ◇ (t ◇ y))) huv).trans
      (h v y z y).symm)

theorem squareRowSurjective73290663 (h : Equation73290663 G) (y : G) :
    Function.Surjective (fun x : G => (y ◇ y) ◇ x) :=
  fun x => ⟨_, (h x y y y).symm⟩

theorem leftInjective125133271 (h : Equation125133271 G) (a : G) :
    Function.Injective (fun x : G => a ◇ x) := by
  intro u v huv
  exact (h u a a a).trans
    ((congrArg (fun t => (((a ◇ a) ◇ t) ◇ ((a ◇ a) ◇ a)) ◇ (a ◇ a)) huv).trans
      (h v a a a).symm)

theorem rightSurjective125133271 (h : Equation125133271 G) (a : G) :
    Function.Surjective (fun x : G => x ◇ a) := by
  obtain ⟨w, z, rfl⟩ : ∃ w z : G, w ◇ z = a := ⟨_, _, (h a a a a).symm⟩
  exact fun x => ⟨_, (h x z z w).symm⟩

theorem rightSurjective163863870 (h : Equation163863870 G) (a : G) :
    Function.Surjective (fun x : G => x ◇ a) :=
  fun x => ⟨_, (h x a a a).symm⟩

theorem rightSurjective163869006 (h : Equation163869006 G) (a : G) :
    Function.Surjective (fun x : G => x ◇ a) :=
  fun x => ⟨_, (h x a a a).symm⟩

theorem squareRowBijective73285871 [Finite G] (h : Equation73285871 G) (a : G) :
    Function.Bijective (fun x : G => (a ◇ a) ◇ x) := by
  have surj : Function.Surjective (fun x : G => (a ◇ a) ◇ x) :=
    fun x => ⟨_, (h x a a).symm⟩
  exact ⟨Finite.injective_iff_surjective.mpr surj, surj⟩

theorem squareRowBijective73288447 [Finite G] (h : Equation73288447 G) (a : G) :
    Function.Bijective (fun x : G => (a ◇ a) ◇ x) := by
  have surj : Function.Surjective (fun x : G => (a ◇ a) ◇ x) :=
    fun x => ⟨_, (h x a a).symm⟩
  exact ⟨Finite.injective_iff_surjective.mpr surj, surj⟩

noncomputable def inverseOnImage (f : G → G) (y : G) : G := by
  classical
  exact if h : ∃ x, f x = y then Classical.choose h else y

omit [Magma G] in
theorem inverseOnImage_left (f : G → G) (hf : Function.Injective f) (x : G) :
    inverseOnImage f (f x) = x := by
  classical
  have h : ∃ t, f t = f x := ⟨x, rfl⟩
  unfold inverseOnImage
  rw [dif_pos h]
  exact hf (Classical.choose_spec h)

theorem pairInvariantOfLeftParameter
    (A B : G → G → G)
    (h : ∀ x y z, x = (A x y ◇ z) ◇ (B x y ◇ z))
    (leftParameter : ∀ x, Function.Surjective (A x))
    (leftInjective : ∀ a : G, Function.Injective (fun x : G => a ◇ x))
    (rightInjective : ∀ a : G, Function.Injective (fun x : G => x ◇ a))
    (a b z w : G) : (a ◇ z) ◇ (b ◇ z) = (a ◇ w) ◇ (b ◇ w) := by
  let x := (a ◇ w) ◇ (b ◇ w)
  obtain ⟨y, hy⟩ := leftParameter x a
  have e := h x y w
  rw [hy] at e
  have hb : B x y = b := rightInjective w (leftInjective (a ◇ w) e.symm)
  simpa only [hy, hb, x] using (h x y z).symm

theorem pairInvariantOfRightParameter
    (A B : G → G → G)
    (h : ∀ x y z, x = (A x y ◇ z) ◇ (B x y ◇ z))
    (rightParameter : ∀ x, Function.Surjective (B x))
    (rightInjective : ∀ a : G, Function.Injective (fun x : G => x ◇ a))
    (a b z w : G) : (a ◇ z) ◇ (b ◇ z) = (a ◇ w) ◇ (b ◇ w) := by
  let x := (a ◇ w) ◇ (b ◇ w)
  obtain ⟨y, hy⟩ := rightParameter x b
  have e := h x y w
  rw [hy] at e
  have ha : A x y = a := rightInjective w (rightInjective (b ◇ w) e.symm)
  simpa only [hy, ha, x] using (h x y z).symm

theorem squaresOfPairInvariant
    (pair : ∀ a b z w : G, (a ◇ z) ◇ (b ◇ z) = (a ◇ w) ◇ (b ◇ w))
    (leftSurjective : ∀ a : G, Function.Surjective (fun x : G => a ◇ x)) : Equation40 G := by
  intro a b
  obtain ⟨z, hz⟩ := leftSurjective a a
  obtain ⟨w, hw⟩ := leftSurjective a b
  simpa only [hz, hw] using pair a a z w

end HNAllLaws.Middle

#print axioms HNAllLaws.Middle.rightInjective71557731
#print axioms HNAllLaws.Middle.squareRowSurjective71557731
#print axioms HNAllLaws.Middle.rightInjective73290663
#print axioms HNAllLaws.Middle.squareRowSurjective73290663
#print axioms HNAllLaws.Middle.leftInjective125133271
#print axioms HNAllLaws.Middle.rightSurjective125133271
#print axioms HNAllLaws.Middle.rightSurjective163863870
#print axioms HNAllLaws.Middle.rightSurjective163869006
#print axioms HNAllLaws.Middle.squareRowBijective73285871
#print axioms HNAllLaws.Middle.squareRowBijective73288447
#print axioms HNAllLaws.Middle.inverseOnImage_left
#print axioms HNAllLaws.Middle.pairInvariantOfLeftParameter
#print axioms HNAllLaws.Middle.pairInvariantOfRightParameter
#print axioms HNAllLaws.Middle.squaresOfPairInvariant
