import equational_theories.HNAllLaws.PairedGroup

namespace HNAllLaws.Middle

theorem pairedSurjective {G : Type*} [Magma G] (B : G → G → G)
    (h : ∀ x y z : G, x = ((y ◇ x) ◇ z) ◇ (B x y ◇ z)) :
    (∀ a : G, Function.Surjective (fun t : G => a ◇ t)) ∧
    (∀ a : G, Function.Surjective (fun t : G => t ◇ a)) := by
  have left (a : G) : Function.Surjective (fun t : G => a ◇ t) := by
    intro t
    let z := B a a ◇ t
    have q : ((a ◇ a) ◇ t) ◇ z = a := (h a a t).symm
    exact ⟨B t (a ◇ a) ◇ z, by simpa only [q] using (h t (a ◇ a) z).symm⟩
  refine ⟨left, fun a t => ?_⟩
  obtain ⟨z, hz⟩ := left (B t t) a
  change B t t ◇ z = a at hz
  exact ⟨(t ◇ t) ◇ z, by simpa only [hz] using (h t t z).symm⟩

end HNAllLaws.Middle

namespace HNAllLaws

theorem Equation90209038_implies_Equation42323216 (G : Type*) [Magma G] [Finite G]
    (h : Equation90209038 G) : Equation42323216 G := by
  obtain ⟨left, right⟩ := Middle.pairedSurjective (fun x y => ((y ◇ y) ◇ x) ◇ (x ◇ y)) h
  exact Middle.hnOf90209038OfBijective h
    (fun a => ⟨Finite.injective_iff_surjective.mpr (left a), left a⟩)
    (fun a => ⟨Finite.injective_iff_surjective.mpr (right a), right a⟩)

end HNAllLaws

#print axioms HNAllLaws.Middle.pairedSurjective
#print axioms HNAllLaws.Equation90209038_implies_Equation42323216
