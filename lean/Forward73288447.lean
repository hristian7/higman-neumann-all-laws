import equational_theories.HNAllLaws.PairedGroup
import equational_theories.Superposition

namespace HNAllLaws.Middle

theorem translations73288447 {G : Type*} [Magma G] [Finite G] (h : Equation73288447 G) :
    (∀ a : G, Function.Bijective (fun z : G => a ◇ z)) ∧
    (∀ a : G, Function.Bijective (fun z : G => z ◇ a)) := by
  let I (a t : G) := Classical.choose ((squareRowBijective73288447 h a).2 t)
  have ir (a t : G) : (a ◇ a) ◇ I a t = t :=
    Classical.choose_spec ((squareRowBijective73288447 h a).2 t)
  have il (a t : G) : I a ((a ◇ a) ◇ t) = t :=
    (squareRowBijective73288447 h a).1 (ir a ((a ◇ a) ◇ t))
  have paired (x y z : G) :
      ((y ◇ x) ◇ z) ◇ ((x ◇ (x ◇ y)) ◇ z) = I y x := by
    simpa only [il] using congrArg (I y) (h x y z).symm
  have move (a b t : G) :
      I (a ◇ b) t = I a b ◇ ((t ◇ (t ◇ (a ◇ b))) ◇ ((b ◇ (b ◇ a)) ◇ t)) :=
    superpose paired paired
  have moveSquare (a b t : G) :
      I (b ◇ ((b ◇ b) ◇ a)) t =
        a ◇ ((t ◇ (t ◇ (b ◇ ((b ◇ b) ◇ a)))) ◇
          ((((b ◇ b) ◇ a) ◇ (((b ◇ b) ◇ a) ◇ b)) ◇ t)) :=
    superpose il move
  have left (a : G) : Function.Surjective (fun t : G => a ◇ t) := by
    intro t
    let k := a ◇ ((a ◇ a) ◇ a)
    have q := moveSquare a a ((k ◇ k) ◇ t)
    change I k ((k ◇ k) ◇ t) = _ at q
    rw [il] at q
    exact ⟨_, q.symm⟩
  have right (a : G) : Function.Surjective (fun t : G => t ◇ a) := by
    intro t
    let x := (t ◇ t) ◇ t
    obtain ⟨z, hz⟩ := left (x ◇ (x ◇ t)) a
    change (x ◇ (x ◇ t)) ◇ z = a at hz
    have q := paired x t z
    change ((t ◇ x) ◇ z) ◇ ((x ◇ (x ◇ t)) ◇ z) = I t ((t ◇ t) ◇ t) at q
    rw [il, hz] at q
    exact ⟨_, q⟩
  exact ⟨fun a => ⟨Finite.injective_iff_surjective.mpr (left a), left a⟩,
    fun a => ⟨Finite.injective_iff_surjective.mpr (right a), right a⟩⟩

end HNAllLaws.Middle

#print axioms HNAllLaws.Middle.translations73288447

namespace HNAllLaws

theorem Equation73288447_implies_Equation42323216 (G : Type*) [Magma G] [Finite G]
    (h : Equation73288447 G) : Equation42323216 G := by
  obtain ⟨left, right⟩ := Middle.translations73288447 h
  intro x y z
  let e := y ◇ y
  let t := e ◇ e
  let a := y ◇ t
  let b := t ◇ (t ◇ y)
  have pair (w : G) : (a ◇ w) ◇ (b ◇ w) = e := by
    apply (left e).1
    exact (h t y w).symm
  obtain ⟨w, hw⟩ := (left a).2 y
  change a ◇ w = y at hw
  have ab : a = b := by
    apply (right w).1
    apply (left (a ◇ w)).1
    exact (congrArg (fun u => u ◇ u) hw).trans (pair w).symm
  have sq (u : G) : u ◇ u = e := by
    obtain ⟨v, hv⟩ := (left a).2 u
    change a ◇ v = u at hv
    simpa only [← ab, hv] using pair v
  exact Middle.hnOf73288447OfBijective h (fun u v => (sq u).trans (sq v).symm)
    left right x y z

end HNAllLaws

#print axioms HNAllLaws.Equation73288447_implies_Equation42323216
