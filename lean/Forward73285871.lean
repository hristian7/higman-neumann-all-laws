import equational_theories.HNAllLaws.PairedGroup
import equational_theories.Superposition
import Mathlib.Tactic.ByContra

namespace HNAllLaws

private theorem idempotent73285871 {G : Type*} [Magma G] [Finite G] (h : Equation73285871 G)
    (finvS : G → G) (hsq : ∀ a : G, finvS a = a ◇ a) (o : G) : ∃ a : G, a ◇ a = a := by
  by_contra hn
  have hne (a : G) : a ◇ a ≠ a := fun e => hn ⟨a, e⟩
  let finv1 (y x : G) := Classical.choose ((Middle.squareRowBijective73285871 h y).2 x)
  have h1r (y x : G) : (y ◇ y) ◇ finv1 y x = x :=
    Classical.choose_spec ((Middle.squareRowBijective73285871 h y).2 x)
  have h1l (y x : G) : finv1 y ((y ◇ y) ◇ x) = x :=
    (Middle.squareRowBijective73285871 h y).1 (h1r y ((y ◇ y) ◇ x))
  have p8 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X1) ◇ X2) ◇ ((X0 ◇ (X1 ◇ X0)) ◇ X2))) = X0 := mod_symm (h ..)
  have p9 (X0 X1 : G) : ((X0 ◇ X0) ◇ (finv1 X0 X1)) = X1 := mod_symm (h1r ..)
  have p10 (X0 X1 : G) : (finv1 X0 ((X0 ◇ X0) ◇ X1)) = X1 := mod_symm (h1l ..)
  have p12 (X0 : G) : (X0 ◇ X0) ≠ X0 := hne _
  have p14 (X0 : G) : (X0 ◇ X0) = (finvS X0) := (hsq _).symm
  have p15 (X0 : G) : (finvS X0) ≠ X0 := by first | exact superpose p12 p14 | exact superpose p14 p12
  have p16 (X0 : G) : (X0 ◇ X0) ≠ X0 := by first | exact superpose p15 p14 | exact superpose p14 p15
  have p18 (X0 X1 : G) : ((finvS X0) ◇ (finv1 X0 X1)) = X1 := by first | exact superpose p9 p14 | exact superpose p14 p9
  have p20 (X0 X1 : G) : (finv1 X0 ((finvS X0) ◇ X1)) = X1 := by first | exact superpose p10 p14 | exact superpose p14 p10
  have p24 (X0 : G) : (finvS X0) = (finv1 X0 (finvS (finvS X0))) := by first | exact superpose p20 p14 | exact superpose p14 p20
  have p94 (X0 X1 : G) : ((finvS X0) ◇ (((finvS X0) ◇ X1) ◇ ((X0 ◇ (finvS X0)) ◇ X1))) = X0 := by first | exact superpose p8 p14 | exact superpose p14 p8
  have p108 (X0 X1 X2 : G) : (((X0 ◇ X1) ◇ X2) ◇ ((X0 ◇ (X1 ◇ X0)) ◇ X2)) = (finv1 X1 X0) := by first | exact superpose p10 p8 | exact superpose p8 p10
  have p137 (X0 X1 : G) : ((finvS X1) ◇ (X0 ◇ ((X1 ◇ (finvS X1)) ◇ (finv1 X1 X0)))) = X1 := by first | exact superpose p94 p18 | exact superpose p18 p94
  have p166 (X0 X1 : G) : (finv1 X0 X0) = (X1 ◇ ((X0 ◇ (finvS X0)) ◇ (finv1 X0 X1))) := by first | exact superpose p20 p137 | exact superpose p137 p20
  have p171 (X0 X1 : G) : (X1 ◇ ((X0 ◇ (X0 ◇ X0)) ◇ (finv1 X0 X1))) = (finv1 X0 X0) := by first | exact superpose p166 p14 | exact superpose p14 p166
  have p240 (X0 X1 X2 : G) : (finv1 X2 (X1 ◇ X0)) = ((finv1 X0 X1) ◇ (((X1 ◇ X0) ◇ (X2 ◇ (X1 ◇ X0))) ◇ ((X1 ◇ (X0 ◇ X1)) ◇ X2))) := superpose p108 p108
  have p251 (X0 X1 X2 : G) : ((((finv1 X1 X0) ◇ (finvS X1)) ◇ X2) ◇ (((finv1 X1 X0) ◇ X0) ◇ X2)) = (finv1 (finvS X1) (finv1 X1 X0)) := by first | exact superpose p108 p18 | exact superpose p18 p108
  have p1538 (X0 X1 : G) : (finvS (((finv1 X0 (finvS X0)) ◇ (finvS X0)) ◇ X1)) = (finv1 (finvS X0) (finv1 X0 (finvS X0))) := superpose p14 p251
  have p1539 (X0 X1 : G) : (((finv1 X0 (finvS X0)) ◇ (finvS X0)) ◇ X1) ≠ (finv1 (finvS X0) (finv1 X0 (finvS X0))) := by first | exact superpose p16 p251 | exact superpose p251 p16
  have p1611 (X0 X1 : G) : (finv1 X0 X0) ≠ (finv1 (finvS X1) (finv1 X1 (finvS X1))) := by first | exact superpose p1539 p171 | exact superpose p171 p1539
  have p1634 (X0 X1 : G) : (finvS (finv1 X0 X0)) = (finv1 (finvS X1) (finv1 X1 (finvS X1))) := by first | exact superpose p1538 p171 | exact superpose p171 p1538
  have p1776 (X0 X1 : G) : (finv1 X1 X1) ≠ (finvS (finv1 X0 X0)) := by first | exact superpose p1611 p1634 | exact superpose p1634 p1611
  have p1780 (X0 X1 : G) : (finv1 X1 (finvS X1)) = ((finvS (finvS X1)) ◇ (finvS (finv1 X0 X0))) := by first | exact superpose p18 p1634 | exact superpose p1634 p18
  have p2333 (X0 X1 : G) : (finvS X0) = ((finvS X0) ◇ ((finvS (finvS X0)) ◇ (finvS (finv1 X1 X1)))) := by first | exact superpose p18 p1780 | exact superpose p1780 p18
  have p4991 (X0 X1 : G) : (finv1 (finvS X0) ((finvS (finvS X0)) ◇ (finvS (finv1 X1 X1)))) = ((finv1 (finvS (finv1 X1 X1)) (finvS (finvS X0))) ◇ ((((finvS (finvS X0)) ◇ (finvS (finv1 X1 X1))) ◇ (finvS X0)) ◇ (((finvS (finvS X0)) ◇ ((finvS (finv1 X1 X1)) ◇ (finvS (finvS X0)))) ◇ (finvS X0)))) := by first | exact superpose p240 p2333 | exact superpose p2333 p240
  have p5104 (X0 X1 : G) : (finv1 (finvS X0) ((finvS (finvS X0)) ◇ (finvS (finv1 X1 X1)))) = ((finv1 (finvS (finv1 X1 X1)) (finvS (finvS X0))) ◇ (finv1 (finvS (finv1 X1 X1)) (finvS (finvS X0)))) := by first | exact superpose p4991 p108 | exact superpose p108 p4991
  have p5120 (X0 X1 : G) : (finv1 (finvS X0) ((finvS (finvS X0)) ◇ (finvS (finv1 X1 X1)))) = (finvS (finv1 (finvS (finv1 X1 X1)) (finvS (finvS X0)))) := superpose p5104 p14
  have p5126 (X0 X1 : G) : (finvS (finv1 X1 X1)) = (finvS (finv1 (finvS (finv1 X1 X1)) (finvS (finvS X0)))) := superpose p5120 p20
  have p5150 (X0 : G) : (finvS (finv1 X0 X0)) = (finvS (finvS (finvS (finv1 X0 X0)))) := by first | exact superpose p5126 p24 | exact superpose p24 p5126
  have p5317 (X0 : G) : (finvS (finv1 X0 X0)) = (finv1 (finvS (finvS (finv1 X0 X0))) (finvS (finvS (finv1 X0 X0)))) := by first | exact superpose p24 p5150 | exact superpose p5150 p24
  exact p1776 o (finvS (finvS (finv1 o o))) (p5317 o).symm

theorem Equation73285871_implies_Equation42323216 (G : Type*) [Magma G] [Finite G]
    (h : Equation73285871 G) : Equation42323216 G := by
  intro x y z
  obtain ⟨e, idem⟩ := idempotent73285871 h (fun a => a ◇ a) (fun _ => rfl) x
  have left := Middle.squareRowBijective73285871 h e
  rw [idem] at left
  have sq (a : G) : a ◇ a = e := by
    obtain ⟨t, ht⟩ := left.2 a
    change e ◇ t = a at ht
    apply left.1
    have q := (h e e t).symm.trans idem.symm
    simpa only [idem, ht] using q
  exact Middle.hnOf73285871OfSquares h (fun a b => (sq a).trans (sq b).symm) x y z

end HNAllLaws

#print axioms HNAllLaws.Equation73285871_implies_Equation42323216
