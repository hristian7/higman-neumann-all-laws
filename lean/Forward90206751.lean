import equational_theories.HNAllLaws.Forward90209038

namespace HNAllLaws

theorem Equation90206751_implies_Equation42323216 (G : Type*) [Magma G] [Finite G]
    (h : Equation90206751 G) : Equation42323216 G := by
  obtain ⟨left, right⟩ := Middle.pairedSurjective (fun x y => ((x ◇ x) ◇ x) ◇ (x ◇ y)) h
  exact Middle.hnOf90206751OfBijective h
    (fun a => ⟨Finite.injective_iff_surjective.mpr (left a), left a⟩)
    (fun a => ⟨Finite.injective_iff_surjective.mpr (right a), right a⟩)

end HNAllLaws

#print axioms HNAllLaws.Equation90206751_implies_Equation42323216
