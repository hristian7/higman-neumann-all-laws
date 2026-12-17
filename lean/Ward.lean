/- SPDX-License-Identifier: Apache-2.0 -/
import equational_theories.HNAllLaws.Replay

namespace HNAllLaws

structure Ward (G : Type*) [Magma G] where
  unit : G
  right_unit : ∀ a : G, a ◇ unit = a
  square : ∀ a : G, a ◇ a = unit
  cancel_right : ∀ a b c : G, (a ◇ c) ◇ (b ◇ c) = a ◇ b

namespace Ward

/-- The right identity, equal squares and the Ward identity follow from ETP's HN law.
The row cancellation argument is adapted from the 48217520 packaging model's `Reverse.lean`. -/
theorem ofHN {G : Type*} [Magma G] (h : Equation42323216 G) (y : G) : Nonempty (Ward G) := by
  let e := y ◇ y
  have onto (a : G) : Function.Surjective (a ◇ ·) := fun b => ⟨_, (h b a a).symm⟩
  have inj : Function.Injective (e ◇ ·) := by
    intro a b hab
    have expand := congrArg (fun t => y ◇ ((t ◇ y) ◇ (((y ◇ y) ◇ y) ◇ y))) hab
    exact (h a y y).trans (expand.trans (h b y y).symm)
  have square (a : G) : a ◇ a = e := by
    have square_row (b : G) : e ◇ (b ◇ b) = e := by
      obtain ⟨z, hz⟩ := onto ((e ◇ e) ◇ e) b
      simpa only [hz] using (h e e z).symm
    exact inj ((square_row a).trans (square_row y).symm)
  have unit (a : G) : a ◇ e = a :=
    (Replay.Equation42323216_implies_Equation11 G h a y).symm
  let f (a : G) := e ◇ a
  have spec (a b c : G) : a = b ◇ ((f a ◇ c) ◇ (f b ◇ c)) := by
    simpa only [square b, unit] using h a b c
  have invol (a : G) : f (f a) = a := by
    simpa only [f, unit] using (spec a e e).symm
  have cancel (a c : G) : (a ◇ c) ◇ f c = a := by
    have q := congrArg f (spec (f a) e c)
    simpa only [invol, f, unit] using q.symm
  have rowInj (b : G) : Function.Injective (b ◇ ·) := by
    intro a a' eq
    have diag (t : G) : b ◇ (f t ◇ f b) = t := by
      simpa only [unit] using (spec t b e).symm
    have eval (t : G) : b ◇ t = f (t ◇ b) := by
      rw [← diag (f (t ◇ b)), invol, cancel]
    have s := congrArg f ((eval a).symm.trans (eq.trans (eval a')))
    exact (cancel a b).symm.trans
      ((congrArg (· ◇ f b) (by simpa only [invol] using s)).trans (cancel a' b))
  refine ⟨⟨e, unit, square, ?_⟩⟩
  intro a b c
  apply rowInj (f b)
  have h₁ := spec (f a) (f b) c
  have h₂ := spec (f a) (f b) e
  simpa only [invol, unit] using h₁.symm.trans h₂

variable {G : Type*} [Magma G] (W : Ward G)

def inv (a : G) : G := W.unit ◇ a

def mul (a b : G) : G := a ◇ W.inv b

theorem inv_unit : W.inv W.unit = W.unit := W.right_unit _

theorem inv_inv (a : G) : W.inv (W.inv a) = a := by
  calc
    W.inv (W.inv a) = (a ◇ a) ◇ (W.unit ◇ a) := by rw [W.square]; rfl
    _ = a := (W.cancel_right a W.unit a).trans (W.right_unit a)

theorem inv_div (a b : G) : W.inv (a ◇ b) = b ◇ a := by
  calc
    W.inv (a ◇ b) = (b ◇ b) ◇ (a ◇ b) := by rw [W.square]; rfl
    _ = b ◇ a := W.cancel_right b a b

theorem shift (a b : G) : (a ◇ b) ◇ W.inv b = a :=
  (W.cancel_right a W.unit b).trans (W.right_unit a)

theorem div_eq_mul_inv (a b : G) : a ◇ b = W.mul a (W.inv b) := by
  change a ◇ b = a ◇ W.inv (W.inv b)
  rw [W.inv_inv]

theorem mul_assoc (a b c : G) : W.mul (W.mul a b) c = W.mul a (W.mul b c) := by
  change (a ◇ W.inv b) ◇ W.inv c = a ◇ W.inv (b ◇ W.inv c)
  rw [W.inv_div]
  calc
    (a ◇ W.inv b) ◇ W.inv c = (a ◇ W.inv b) ◇ ((W.inv c ◇ b) ◇ W.inv b) := by rw [W.shift]
    _ = a ◇ (W.inv c ◇ b) := W.cancel_right a _ _

theorem inv_mul (a b : G) : W.inv (W.mul a b) = W.mul (W.inv b) (W.inv a) := by
  change W.inv (a ◇ W.inv b) = W.inv b ◇ W.inv (W.inv a)
  rw [W.inv_div, W.inv_inv]

theorem mul_unit (a : G) : W.mul a W.unit = a := by
  unfold mul
  rw [W.inv_unit, W.right_unit]

theorem unit_mul (a : G) : W.mul W.unit a = a := W.inv_inv a

theorem inv_mul_self (a : G) : W.mul (W.inv a) a = W.unit := W.square _

theorem mul_inv_self (a : G) : W.mul a (W.inv a) = W.unit := by
  unfold mul
  rw [W.inv_inv, W.square]

theorem mul_inv_cancel (a b : G) : W.mul a (W.mul (W.inv a) b) = b := by
  rw [← W.mul_assoc, W.mul_inv_self, W.unit_mul]

theorem inv_mul_cancel (a b : G) : W.mul (W.inv a) (W.mul a b) = b := by
  rw [← W.mul_assoc, W.inv_mul_self, W.unit_mul]

end Ward

macro "normalize_ward " w:term : tactic =>
  `(tactic| simp only [Ward.div_eq_mul_inv $w, Ward.inv_mul $w, Ward.inv_inv $w,
    Ward.mul_assoc $w, Ward.inv_unit $w, Ward.mul_unit $w, Ward.unit_mul $w,
    Ward.inv_mul_self $w, Ward.mul_inv_self $w, Ward.mul_inv_cancel $w, Ward.inv_mul_cancel $w])

end HNAllLaws

#print axioms HNAllLaws.Ward.ofHN
#print axioms HNAllLaws.Ward.inv_unit
#print axioms HNAllLaws.Ward.inv_inv
#print axioms HNAllLaws.Ward.inv_div
#print axioms HNAllLaws.Ward.shift
#print axioms HNAllLaws.Ward.div_eq_mul_inv
#print axioms HNAllLaws.Ward.mul_assoc
#print axioms HNAllLaws.Ward.inv_mul
#print axioms HNAllLaws.Ward.mul_unit
#print axioms HNAllLaws.Ward.unit_mul
#print axioms HNAllLaws.Ward.inv_mul_self
#print axioms HNAllLaws.Ward.mul_inv_self
#print axioms HNAllLaws.Ward.mul_inv_cancel
#print axioms HNAllLaws.Ward.inv_mul_cancel
