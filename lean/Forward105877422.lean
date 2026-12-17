import equational_theories.HNAllLaws.PairedGroup
import equational_theories.Superposition

namespace HNAllLaws

theorem Equation105877422_implies_Equation42323216 (G : Type*) [Magma G] [Finite G]
    (h : Equation105877422 G) : Equation42323216 G := by
  have law (x y z : G) :
      (((y ◇ y) ◇ (y ◇ x)) ◇ z) ◇ (((x ◇ x) ◇ y) ◇ z) = x := (h x y z).symm
  have recovery (a t : G) :
      a ◇ (((t ◇ t) ◇ (a ◇ a)) ◇ (((a ◇ a) ◇ a) ◇ ((a ◇ a) ◇ t))) = t :=
    superpose law law
  have left (a : G) : Function.Surjective (fun t : G => a ◇ t) :=
    fun t => ⟨_, recovery a t⟩
  have right (a : G) : Function.Surjective (fun t : G => t ◇ a) := by
    intro t
    obtain ⟨z, hz⟩ := left ((t ◇ t) ◇ t) a
    change ((t ◇ t) ◇ t) ◇ z = a at hz
    exact ⟨_, by simpa only [hz] using law t t z⟩
  exact Middle.hnOf105877422OfBijective h
    (fun a => ⟨Finite.injective_iff_surjective.mpr (left a), left a⟩)
    (fun a => ⟨Finite.injective_iff_surjective.mpr (right a), right a⟩)

end HNAllLaws

#print axioms HNAllLaws.Equation105877422_implies_Equation42323216
