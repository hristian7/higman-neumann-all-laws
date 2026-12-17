import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward
import Mathlib.Data.Fintype.Card

namespace HNAllLaws

set_option maxHeartbeats 1500000 in
theorem Equation48273390_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation48273390 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    have onto0 (y : G) : Function.Surjective (fun v => (y ◇ v)) := by
      intro t
      have inj : Function.Injective (fun x : G => (y ◇ ((((t ◇ t) ◇ x) ◇ ((t ◇ x) ◇ y)) ◇ (x ◇ t)))) := by
        intro a b hab
        exact (h a y t t).trans
          ((congrArg (fun hole : G => hole) hab).trans (h b y t t).symm)
      obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
      exact ⟨((((t ◇ t) ◇ a) ◇ ((t ◇ a) ◇ y)) ◇ (a ◇ t)), ha⟩
    let finv0 (y t : G) : G := Classical.choose (onto0 y t)
    have h0r (y a : G) : (y ◇ (finv0 y a)) = a := Classical.choose_spec (onto0 y a)
    have h0l (y a : G) : finv0 y (y ◇ a) = a :=
      Finite.injective_iff_surjective.mpr (onto0 y) (h0r y (y ◇ a))
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq8 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X0) ◇ X1)) ◇ (X0 ◇ X3))) = X0 := mod_symm (h ..)
    have eq9 (X0 X1 : G) : (X0 ◇ (finv0 X0 X1)) = X1 := mod_symm (h0r ..)
    have eq10 (X0 X1 : G) : (finv0 X0 (X0 ◇ X1)) = X1 := mod_symm (h0l ..)
    have eq11 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq16 (X0 X1 X2 X3 : G) : ((finv0 (X1 ◇ X2) X0) ◇ ((((X3 ◇ X3) ◇ X2) ◇ X0) ◇ (X2 ◇ X1))) = X2 := superpose eq9 eq8 -- superposition 8,9
    have eq20 (X0 X1 X2 X3 : G) : ((((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X0) ◇ X1)) ◇ (X0 ◇ X3)) = (finv0 X1 X0) := superpose eq8 eq10 -- superposition 10,8
    have eq33 (X0 X1 X2 X3 : G) : ((finv0 ((finv0 X1 X0) ◇ X1) X2) ◇ ((((X3 ◇ X3) ◇ X1) ◇ X2) ◇ X0)) = X1 := superpose eq9 eq16 -- superposition 16,9
    have eq38 (X0 X1 X2 X3 : G) : ((((X3 ◇ X3) ◇ X0) ◇ X2) ◇ (X0 ◇ X1)) = (finv0 (finv0 (X1 ◇ X0) X2) X0) := superpose eq16 eq10 -- superposition 10,16
    have eq114 (X0 X1 X2 X3 : G) : (X1 ◇ X3) = (finv0 (((X2 ◇ X2) ◇ X1) ◇ ((X3 ◇ X1) ◇ X0)) (finv0 X0 X1)) := superpose eq20 eq10 -- superposition 10,20
    have eq400 (X0 X1 X2 X3 : G) : ((((X3 ◇ X3) ◇ X0) ◇ X2) ◇ X1) = (finv0 (finv0 ((finv0 X0 X1) ◇ X0) X2) X0) := superpose eq33 eq10 -- superposition 10,33
    have eq486 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (finv0 (((X3 ◇ X3) ◇ X1) ◇ X2) (finv0 (finv0 (X0 ◇ X1) X2) X1)) := superpose eq38 eq10 -- superposition 10,38
    have eq1120 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ X3) = ((((X4 ◇ X4) ◇ X1) ◇ X2) ◇ X3) := superpose eq400 eq400 -- superposition 400,400
    have eq3319 (X0 X1 X2 X3 X4 X5 : G) : (X2 ◇ ((X4 ◇ X4) ◇ X1)) = (finv0 (((X5 ◇ X5) ◇ X2) ◇ ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ X3)) (finv0 X3 X2)) := superpose eq1120 eq114 -- superposition 114,1120
    have eq3443 (X0 X1 X2 X4 : G) : (X2 ◇ ((X0 ◇ X0) ◇ X1)) = (X2 ◇ ((X4 ◇ X4) ◇ X1)) := superpose eq114 eq3319 -- forward demodulation 3319,114
    have eq4180 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ X2) = (finv0 X0 (X0 ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq3443 eq10 -- superposition 10,3443
    have eq4345 (X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X2) = ((X3 ◇ X3) ◇ X2) := superpose eq10 eq4180 -- forward demodulation 4180,10
    have eq5548 (X0 X1 X2 : G) : (finv0 (X2 ◇ X2) ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq4345 eq10 -- superposition 10,4345
    have eq5563 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (X2 ◇ X2)) = (finv0 (((X3 ◇ X3) ◇ X1) ◇ X4) (finv0 (finv0 ((X0 ◇ X0) ◇ X1) X4) X1)) := superpose eq4345 eq486 -- superposition 486,4345
    have eq5605 (X0 X1 X2 : G) : (X1 ◇ (X0 ◇ X0)) = (X1 ◇ (X2 ◇ X2)) := superpose eq486 eq5563 -- forward demodulation 5563,486
    have eq7273 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (finv0 (X2 ◇ X2) ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq5605 eq5548 -- superposition 5548,5605
    have eq7377 (X1 X3 : G) : (X1 ◇ X1) = (X3 ◇ X3) := superpose eq5548 eq7273 -- forward demodulation 7273,5548
    have eq8532 (X0 : G) : (X0 ◇ X0) ≠ (sK0 ◇ sK0) := superpose eq7377 eq11 -- superposition 11,7377
    subsumption eq8532 eq7377
  have rowOnto (y : G) : Function.Surjective (y ◇ ·) :=
    fun x => ⟨_, (h x y y y).symm⟩
  have rowInj (y : G) : Function.Injective (y ◇ ·) :=
    Finite.injective_iff_surjective.mpr (rowOnto y)
  have h11 : Equation11 G := by
    intro a b
    let e := b ◇ b
    let f : G → G := (e ◇ ·)
    let r : G → G := (· ◇ e)
    have sq (x : G) : x ◇ x = e := h40 x b
    have ee : e ◇ e = e := sq e
    have rf (w : G) : r w = f (f w) := by
      apply rowInj (r w)
      calc
        r w ◇ r w = e := sq _
        _ = r w ◇ f (f w) := by
          simpa only [sq (w ◇ e), ee, f, r, e] using h e (w ◇ e) b w
    have f6 (x : G) : x = f (f (f (f (f (f x))))) := by
      have hx : x = f (r (r (f x))) := by
        simpa only [sq x, ee, f, r, e] using h x e b x
      simpa only [rf] using hx
    have f4 (x : G) : x = f (f (f (f x))) := by
      have hx : e = x ◇ r (f (f x)) := by
        simpa only [ee, f, r, e] using h e x b e
      simpa only [rf] using rowInj x ((sq x).trans hx)
    have f2 (x : G) : f (f x) = x :=
      (congrArg (fun t => f (f t)) (f4 x)).trans (f6 x).symm
    exact ((rf a).trans (f2 a)).symm
  let finvL (x y : G) := Classical.choose (rowOnto x y)
  have hLR (x y : G) : x ◇ finvL x y = y := Classical.choose_spec (rowOnto x y)
  have hLL (x y : G) : finvL x (x ◇ y) = y := rowInj x (hLR x (x ◇ y))
  have colInj (x : G) : Function.Injective (· ◇ x) := by
    intro a b hab
    have outer := rowInj x ((h x x x a).symm.trans (h x x x b))
    exact rowInj x (rowInj ((((x ◇ x) ◇ x) ◇ ((b ◇ x) ◇ x))) (by simpa only [hab] using outer))
  have colOnto (x : G) := Finite.injective_iff_surjective.mp (colInj x)
  let finvR (x y : G) := Classical.choose (colOnto x y)
  have hRR (x y : G) : finvR x y ◇ x = y := Classical.choose_spec (colOnto x y)
  have hRL (x y : G) : finvR x (y ◇ x) = y := colInj x (hRR x (y ◇ x))
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq12 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X0) ◇ X1)) ◇ (X0 ◇ X3))) = X0 := mod_symm (h ..)
  have eq13 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := mod_symm (h40 ..)
  have eq14 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := mod_symm (h11 ..)
  have eq15 (X0 X1 : G) : (X0 ◇ (finvL X0 X1)) = X1 := mod_symm (hLR ..)
  have eq16 (X0 X1 : G) : (finvL X0 (X0 ◇ X1)) = X1 := mod_symm (hLL ..)
  have eq17 (X0 X1 : G) : ((finvR X0 X1) ◇ X0) = X1 := mod_symm (hRR ..)
  have eq18 (X0 X1 : G) : (finvR X0 (X1 ◇ X0)) = X1 := mod_symm (hRL ..)
  have eq19 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq40 (X0 X1 : G) : (finvL (finvR X1 X0) X0) = X1 := superpose eq17 eq16 -- superposition 16,17
  have eq63 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ X1)) ◇ (X3 ◇ (finvR X3 X0)))) = X3 := superpose eq17 eq12 -- superposition 12,17
  have eq69 (X0 X1 X2 : G) : ((X2 ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X1 ◇ X2))) = X1 := superpose eq14 eq12 -- superposition 12,14
  have eq73 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ X0))) = X3 := superpose eq13 eq12 -- superposition 12,13
  have eq77 (X0 X1 X2 X3 : G) : (finvR X3 X0) = (X1 ◇ ((((X2 ◇ X2) ◇ (finvR X3 X0)) ◇ ((X3 ◇ (finvR X3 X0)) ◇ X1)) ◇ X0)) := superpose eq17 eq12 -- superposition 12,17
  have eq78 (X0 X1 X2 : G) : (X2 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X1 ◇ X1) ◇ X2))) = X1 := superpose eq14 eq12 -- superposition 12,14
  have eq81 (X0 X1 X2 X3 : G) : (X1 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X0) ◇ X1))) = X3 := superpose eq14 eq73 -- forward demodulation 73,14
  have eq185 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ X0))) = X1 := superpose eq13 eq69 -- superposition 69,13
  have eq188 (X0 X1 X2 : G) : (((finvL X1 X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ X0)) = X1 := superpose eq15 eq69 -- superposition 69,15
  have eq209 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ X1)) = X1 := superpose eq14 eq185 -- forward demodulation 185,14
  have eq270 (X0 X1 X2 : G) : (finvL (X2 ◇ X2) X0) = (X1 ◇ (X0 ◇ (((finvL (X2 ◇ X2) X0) ◇ (finvL (X2 ◇ X2) X0)) ◇ X1))) := superpose eq15 eq78 -- superposition 78,15
  have eq284 (X0 X1 X2 : G) : ((finvL (X1 ◇ X1) X0) ◇ (((X2 ◇ X2) ◇ X1) ◇ X0)) = X1 := superpose eq15 eq78 -- superposition 78,15
  have eq345 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ X0) ◇ (X0 ◇ X0)) = (X1 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq69 eq81 -- superposition 81,69
  have eq423 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ X0) = (X1 ◇ (X0 ◇ ((X3 ◇ X3) ◇ X1))) := superpose eq14 eq345 -- forward demodulation 345,14
  have eq477 (X0 X1 X2 X3 : G) : (X1 ◇ ((((X2 ◇ X2) ◇ X3) ◇ X0) ◇ (X3 ◇ (finvR X3 (finvR X1 X0))))) = X3 := superpose eq17 eq63 -- superposition 63,17
  have eq2982 (X0 X1 X2 X3 X4 X5 : G) : ((((X4 ◇ X4) ◇ (finvR X0 X1)) ◇ ((X0 ◇ (finvR X0 X1)) ◇ (X3 ◇ X3))) ◇ X1) = (X2 ◇ ((finvR X0 X1) ◇ ((X5 ◇ X5) ◇ X2))) := superpose eq77 eq81 -- superposition 81,77
  have eq3004 (X0 X1 X2 X4 X5 : G) : (X2 ◇ ((finvR X0 X1) ◇ ((X5 ◇ X5) ◇ X2))) = ((((X4 ◇ X4) ◇ (finvR X0 X1)) ◇ (X0 ◇ (finvR X0 X1))) ◇ X1) := superpose eq14 eq2982 -- forward demodulation 2982,14
  have eq8137 (X0 X1 X2 : G) : ((finvL X0 X2) ◇ X0) = (finvR (((X1 ◇ X1) ◇ X0) ◇ X2) X0) := superpose eq188 eq18 -- superposition 18,188
  have eq10089 (X0 X1 X2 : G) : (finvL (X0 ◇ X0) X2) = (finvR (((X1 ◇ X1) ◇ X0) ◇ X2) X0) := superpose eq284 eq18 -- superposition 18,284
  have eq10103 (X0 X2 : G) : (finvL (X0 ◇ X0) X2) = ((finvL X0 X2) ◇ X0) := superpose eq8137 eq10089 -- forward demodulation 10089,8137
  have eq13883 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ ((X0 ◇ (sK1 ◇ ((X1 ◇ X1) ◇ X0))) ◇ sK2))) := superpose eq423 eq19 -- superposition 19,423
  have eq14151 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ ((((X1 ◇ X1) ◇ X0) ◇ (sK1 ◇ X0)) ◇ sK2))) := superpose eq209 eq13883 -- superposition 13883,209
  have eq27370 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (X0 ◇ ((finvR sK1 sK2) ◇ ((X1 ◇ X1) ◇ X0))))) := superpose eq3004 eq14151 -- superposition 14151,3004
  have eq27462 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (finvL (X0 ◇ X0) (finvR sK1 sK2)))) := superpose eq270 eq27370 -- superposition 27370,270
  have eq27468 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ ((finvL X0 (finvR sK1 sK2)) ◇ X0))) := superpose eq10103 eq27462 -- forward demodulation 27462,10103
  have eq27554 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (X0 ◇ (finvR X0 (finvR sK1 sK2))))) := superpose eq40 eq27468 -- superposition 27468,40
  have eq27715 : sK0 ≠ sK0 := superpose eq477 eq27554 -- superposition 27554,477
  subsumption eq27715 rfl

set_option maxHeartbeats 1500000 in
theorem Equation73292531_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation73292531 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    have onto0 (y : G) : Function.Surjective (fun v => ((y ◇ y) ◇ v)) := by
      intro t
      have inj : Function.Injective (fun x : G => ((y ◇ y) ◇ (((t ◇ x) ◇ t) ◇ ((x ◇ (x ◇ t)) ◇ t)))) := by
        intro a b hab
        exact (h a y t t).trans
          ((congrArg (fun hole : G => hole) hab).trans (h b y t t).symm)
      obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
      exact ⟨(((t ◇ a) ◇ t) ◇ ((a ◇ (a ◇ t)) ◇ t)), ha⟩
    let finv0 (y t : G) : G := Classical.choose (onto0 y t)
    have h0r (y a : G) : ((y ◇ y) ◇ (finv0 y a)) = a := Classical.choose_spec (onto0 y a)
    have h0l (y a : G) : finv0 y ((y ◇ y) ◇ a) = a :=
      Finite.injective_iff_surjective.mpr (onto0 y) (h0r y ((y ◇ y) ◇ a))
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq8 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X0) ◇ X3) ◇ ((X0 ◇ (X0 ◇ X2)) ◇ X3))) = X0 := mod_symm (h ..)
    have eq10 (X0 X1 : G) : (finv0 X0 ((X0 ◇ X0) ◇ X1)) = X1 := mod_symm (h0l ..)
    have eq11 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq19 (X0 X1 X2 X3 : G) : (((X2 ◇ X0) ◇ X3) ◇ ((X0 ◇ (X0 ◇ X2)) ◇ X3)) = (finv0 X1 X0) := superpose eq8 eq10 -- superposition 10,8
    have eq41 (X0 X1 X4 : G) : (finv0 X0 X1) = (finv0 X4 X1) := superpose eq19 eq19 -- superposition 19,19
    have eq43 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ (finv0 X0 X1)) = X1 := superpose eq19 eq8 -- superposition 8,19
    have eq66 (X0 X1 X2 : G) : (finv0 X0 ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq41 eq10 -- superposition 10,41
    have eq87 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ X2) ◇ X0) := superpose eq10 eq43 -- superposition 43,10
    have eq290 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ (finv0 X2 X3)) = X3 := superpose eq87 eq43 -- superposition 43,87
    have eq428 (X0 X1 X2 X3 : G) : (finv0 X3 (X1 ◇ X1)) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (finv0 X2 X0)) ◇ X0) := superpose eq290 eq19 -- superposition 19,290
    have eq453 (X0 X1 X3 : G) : (X0 ◇ X0) = (finv0 X3 (X1 ◇ X1)) := superpose eq43 eq428 -- forward demodulation 428,43
    have eq607 (X0 X2 : G) : (X0 ◇ X0) = (X2 ◇ X2) := superpose eq453 eq66 -- superposition 66,453
    have eq890 (X0 : G) : (X0 ◇ X0) ≠ (sK1 ◇ sK1) := superpose eq607 eq11 -- superposition 11,607
    subsumption eq890 eq607
  classical
  by_cases carrier : Nonempty G
  · obtain ⟨a₀⟩ := carrier
    let e := a₀ ◇ a₀
    have sq (x : G) : x ◇ x = e := h40 x a₀
    have spec (x w : G) : x = e ◇ ((e ◇ w) ◇ ((x ◇ e) ◇ w)) := by
      simpa only [sq x] using h x a₀ x w
    have ontoE : Function.Surjective (e ◇ ·) := fun x => ⟨_, (spec x e).symm⟩
    have injE : Function.Injective (e ◇ ·) := Finite.injective_iff_surjective.mpr ontoE
    have rowOnto (y : G) : Function.Surjective (y ◇ ·) := by
      intro a
      obtain ⟨w, hw⟩ := ontoE y
      have hx := injE (spec (e ◇ a) w)
      change e ◇ w = y at hw
      rw [hw] at hx
      exact ⟨_, hx.symm⟩
    have ontoBefore : Function.Surjective (· ◇ e) := by
      apply Finite.injective_iff_surjective.mp
      intro a b hab
      exact (spec a e).trans
        ((congrArg (fun t => e ◇ ((e ◇ e) ◇ (t ◇ e))) hab).trans (spec b e).symm)
    have colOnto (w : G) : Function.Surjective (· ◇ w) := by
      apply Finite.injective_iff_surjective.mp
      intro a b hab
      obtain ⟨x, hx⟩ := ontoBefore a
      obtain ⟨y, hy⟩ := ontoBefore b
      change x ◇ e = a at hx
      change y ◇ e = b at hy
      change a ◇ w = b ◇ w at hab
      have hxy : x = y := (spec x w).trans <| by
        rw [hx, hab, ← hy]
        exact (spec y w).symm
      exact hx.symm.trans ((congrArg (· ◇ e) hxy).trans hy)
    let finvL (x y : G) := Classical.choose (rowOnto x y)
    let finvR (x y : G) := Classical.choose (colOnto x y)
    have hLR (x y : G) : x ◇ finvL x y = y := Classical.choose_spec (rowOnto x y)
    have hLL (x y : G) : finvL x (x ◇ y) = y :=
      Finite.injective_iff_surjective.mpr (rowOnto x) (hLR x (x ◇ y))
    have hRR (x y : G) : finvR x y ◇ x = y := Classical.choose_spec (colOnto x y)
    have hRL (x y : G) : finvR x (y ◇ x) = y :=
      Finite.injective_iff_surjective.mpr (colOnto x) (hRR x (y ◇ x))
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, sK2, nh⟩ := nh
    let sKf3 : G := (sK1 ◇ sK1)
    let sKf4 : G := (sKf3 ◇ sK0)
    let sKf5 : G := (sKf4 ◇ sK2)
    let sKf6 : G := (sKf3 ◇ sK1)
    let sKf7 : G := (sKf6 ◇ sK2)
    let sKf8 : G := (sKf5 ◇ sKf7)
    let sKf9 : G := (sK1 ◇ sKf8)
    have eq11 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
    have eq12 (X0 X1 : G) : (finvR X0 (X1 ◇ X0)) = X1 := mod_symm (hRL ..)
    have eq13 (X0 X1 : G) : ((finvR X0 X1) ◇ X0) = X1 := mod_symm (hRR ..)
    have eq14 (X0 X1 : G) : (finvL X0 (X0 ◇ X1)) = X1 := mod_symm (hLL ..)
    have eq15 (X0 X1 : G) : (X0 ◇ (finvL X0 X1)) = X1 := mod_symm (hLR ..)
    have eq16 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
    have eq17 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X0) ◇ X3) ◇ ((X0 ◇ (X0 ◇ X2)) ◇ X3))) = X0 := mod_symm (h ..)
    have eq18 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 18
    have eq19 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq18 ..) -- reorient equations 18
    have eq20 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 20
    have eq21 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq20 ..) -- reorient equations 20
    have eq22 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 22
    have eq23 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq22 ..) -- reorient equations 22
    have eq24 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 24
    have eq25 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq24 ..) -- reorient equations 24
    have eq26 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 26
    have eq27 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq26 ..) -- reorient equations 26
    have eq28 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 28
    have eq29 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq28 ..) -- reorient equations 28
    have eq30 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 30
    have eq31 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq30 ..) -- reorient equations 30
    have eq32 : sK0 ≠ sKf9 := mod_symm eq11 -- definition folding 11,31,29,27,25,19,23,21,19
    have eq51 (X0 X1 : G) : (finvR (finvL X0 X1) X1) = X0 := superpose eq15 eq12 -- superposition 12,15
    have eq55 (X0 : G) : (X0 ◇ X0) = sKf3 := superpose eq19 eq16 -- superposition 16,19
    have eq69 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ ((X0 ◇ (X3 ◇ X3)) ◇ X1))) = X0 := superpose eq16 eq17 -- superposition 17,16
    have eq80 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X4) ◇ (X0 ◇ ((X3 ◇ (X3 ◇ X3)) ◇ (((X2 ◇ X0) ◇ X1) ◇ ((X0 ◇ (X0 ◇ X2)) ◇ X1))))) = X3 := superpose eq17 eq17 -- superposition 17,17
    have eq82 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ ((X0 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)))) = X0 := superpose eq16 eq17 -- superposition 17,16
    have eq97 (X0 X1 X2 X3 : G) : ((X2 ◇ X2) ◇ (((X1 ◇ X0) ◇ (X0 ◇ (X0 ◇ X1))) ◇ (X3 ◇ X3))) = X0 := superpose eq16 eq17 -- superposition 17,16
    have eq111 (X0 X2 X3 : G) : (sKf3 ◇ (((X2 ◇ X0) ◇ X3) ◇ ((X0 ◇ (X0 ◇ X2)) ◇ X3))) = X0 := superpose eq55 eq17 -- backward demodulation 17,55
    have eq117 (X0 X1 X2 : G) : (sKf3 ◇ ((X1 ◇ X2) ◇ ((X0 ◇ (X0 ◇ (finvR X0 X1))) ◇ X2))) = X0 := superpose eq13 eq111 -- superposition 111,13
    have eq119 (X0 : G) : sK0 = (sKf3 ◇ ((sKf4 ◇ X0) ◇ ((sK0 ◇ (sK0 ◇ sKf3)) ◇ X0))) := superpose eq21 eq111 -- superposition 111,21
    have eq127 (X0 X1 X2 : G) : (sKf3 ◇ ((((finvL X0 X1) ◇ X0) ◇ X2) ◇ ((X0 ◇ X1) ◇ X2))) = X0 := superpose eq15 eq111 -- superposition 111,15
    have eq136 (X0 X1 X2 : G) : (sKf3 ◇ (((X1 ◇ X0) ◇ (finvL (X0 ◇ (X0 ◇ X1)) X2)) ◇ X2)) = X0 := superpose eq15 eq111 -- superposition 111,15
    have eq138 (X0 X1 X2 : G) : (((X0 ◇ X1) ◇ X2) ◇ ((X1 ◇ (X1 ◇ X0)) ◇ X2)) = (finvL sKf3 X1) := superpose eq111 eq14 -- superposition 14,111
    have eq199 : sK0 = (sKf3 ◇ ((sKf4 ◇ (sK0 ◇ (sK0 ◇ sKf3))) ◇ sKf3)) := superpose eq55 eq119 -- superposition 119,55
    have eq408 (X0 : G) : (sKf3 ◇ (sKf7 ◇ ((X0 ◇ (X0 ◇ (finvR X0 sKf6))) ◇ sK2))) = X0 := superpose eq27 eq117 -- superposition 117,27
    have eq583 (X0 X1 : G) : (sKf3 ◇ ((((finvL X1 X1) ◇ X1) ◇ X0) ◇ (sKf3 ◇ X0))) = X1 := superpose eq55 eq127 -- superposition 127,55
    have eq642 (X0 X1 : G) : (sKf3 ◇ ((sKf3 ◇ (finvL (X1 ◇ sKf3) X0)) ◇ X0)) = X1 := superpose eq55 eq136 -- superposition 136,55
    have eq861 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ ((sKf3 ◇ X1) ◇ ((X0 ◇ sKf3) ◇ X1))) = X0 := superpose eq55 eq69 -- forward demodulation 69,55
    have eq862 (X0 X1 : G) : (sKf3 ◇ ((sKf3 ◇ X1) ◇ ((X0 ◇ sKf3) ◇ X1))) = X0 := superpose eq55 eq861 -- forward demodulation 861,55
    have eq907 (X0 : G) : (sKf3 ◇ (sKf3 ◇ ((X0 ◇ sKf3) ◇ sKf3))) = X0 := superpose eq55 eq862 -- superposition 862,55
    have eq913 (X0 : G) : (sKf3 ◇ ((sKf3 ◇ (X0 ◇ sKf3)) ◇ sKf3)) = X0 := superpose eq55 eq862 -- superposition 862,55
    have eq935 (X0 : G) : (finvL sKf3 X0) = (sKf3 ◇ ((X0 ◇ sKf3) ◇ sKf3)) := superpose eq907 eq14 -- superposition 14,907
    have eq957 (X0 : G) : (finvL sKf3 X0) = ((sKf3 ◇ (X0 ◇ sKf3)) ◇ sKf3) := superpose eq913 eq14 -- superposition 14,913
    have eq991 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ (sKf3 ◇ ((X0 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)))) = X0 := superpose eq55 eq82 -- forward demodulation 82,55
    have eq992 (X0 X1 : G) : (sKf3 ◇ (sKf3 ◇ ((X0 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)))) = X0 := superpose eq55 eq991 -- forward demodulation 991,55
    have eq1151 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ (((X1 ◇ X0) ◇ (X0 ◇ (X0 ◇ X1))) ◇ sKf3)) = X0 := superpose eq55 eq97 -- forward demodulation 97,55
    have eq1152 (X0 X1 : G) : (sKf3 ◇ (((X1 ◇ X0) ◇ (X0 ◇ (X0 ◇ X1))) ◇ sKf3)) = X0 := superpose eq55 eq1151 -- forward demodulation 1151,55
    have eq1525 (X0 X3 X4 : G) : ((X4 ◇ X4) ◇ (X0 ◇ ((X3 ◇ (X3 ◇ X3)) ◇ (finvL sKf3 X0)))) = X3 := superpose eq138 eq80 -- forward demodulation 80,138
    have eq1526 (X0 X3 X4 : G) : ((X4 ◇ X4) ◇ (X0 ◇ ((X3 ◇ sKf3) ◇ (finvL sKf3 X0)))) = X3 := superpose eq55 eq1525 -- forward demodulation 1525,55
    have eq1527 (X0 X3 : G) : (sKf3 ◇ (X0 ◇ ((X3 ◇ sKf3) ◇ (finvL sKf3 X0)))) = X3 := superpose eq55 eq1526 -- forward demodulation 1526,55
    have eq1530 (X0 X1 : G) : (finvR sKf3 X0) = (sKf3 ◇ (X1 ◇ (X0 ◇ (finvL sKf3 X1)))) := superpose eq13 eq1527 -- superposition 1527,13
    have eq1540 (X0 X1 : G) : (finvL sKf3 X1) = (X0 ◇ ((X1 ◇ sKf3) ◇ (finvL sKf3 X0))) := superpose eq1527 eq14 -- superposition 14,1527
    have eq6035 (X0 : G) : (sKf3 ◇ ((((finvL X0 X0) ◇ X0) ◇ sKf3) ◇ sKf3)) = X0 := superpose eq55 eq583 -- superposition 583,55
    have eq6059 (X0 : G) : (finvL sKf3 ((finvL X0 X0) ◇ X0)) = X0 := superpose eq935 eq6035 -- forward demodulation 6035,935
    have eq6070 (X0 : G) : sKf3 = (finvR X0 ((finvL X0 X0) ◇ X0)) := superpose eq6059 eq51 -- superposition 51,6059
    have eq6072 (X0 : G) : sKf3 = (finvL X0 X0) := superpose eq12 eq6070 -- forward demodulation 6070,12
    have eq6121 (X0 : G) : (finvR sKf3 X0) = X0 := superpose eq6072 eq51 -- superposition 51,6072
    have eq6344 (X0 X1 : G) : (sKf3 ◇ (X1 ◇ (X0 ◇ (finvL sKf3 X1)))) = X0 := superpose eq6121 eq1530 -- backward demodulation 1530,6121
    have eq6413 (X1 : G) : (X1 ◇ sKf3) = (sKf3 ◇ (finvL sKf3 X1)) := superpose eq1540 eq6344 -- superposition 6344,1540
    have eq6414 (X1 : G) : (X1 ◇ sKf3) = X1 := superpose eq15 eq6413 -- forward demodulation 6413,15
    have eq6418 (X0 X1 : G) : (sKf3 ◇ ((sKf3 ◇ (finvL X1 X0)) ◇ X0)) = X1 := superpose eq6414 eq642 -- backward demodulation 642,6414
    have eq6421 (X0 : G) : (finvL sKf3 X0) = ((sKf3 ◇ X0) ◇ sKf3) := superpose eq6414 eq957 -- backward demodulation 957,6414
    have eq6422 (X0 X1 : G) : (finvL sKf3 X1) = (X0 ◇ (X1 ◇ (finvL sKf3 X0))) := superpose eq6414 eq1540 -- backward demodulation 1540,6414
    have eq6424 (X0 X1 : G) : (sKf3 ◇ ((X1 ◇ X0) ◇ (X0 ◇ (X0 ◇ X1)))) = X0 := superpose eq6414 eq1152 -- backward demodulation 1152,6414
    have eq6430 : sK0 = (sKf3 ◇ (sKf4 ◇ (sK0 ◇ (sK0 ◇ sKf3)))) := superpose eq6414 eq199 -- backward demodulation 199,6414
    have eq6532 : sK0 = (sKf3 ◇ (sKf4 ◇ (sK0 ◇ sK0))) := superpose eq6414 eq6430 -- forward demodulation 6430,6414
    have eq6533 (X0 : G) : (sKf3 ◇ X0) = (finvL sKf3 X0) := superpose eq6414 eq6421 -- forward demodulation 6421,6414
    have eq6538 : sK0 = (sKf3 ◇ (sKf4 ◇ sKf3)) := superpose eq55 eq6532 -- forward demodulation 6532,55
    have eq6540 : sK0 = (sKf3 ◇ sKf4) := superpose eq6414 eq6538 -- forward demodulation 6538,6414
    have eq6542 (X0 : G) : (sKf3 ◇ (sKf3 ◇ (X0 ◇ sKf3))) = X0 := superpose eq55 eq6424 -- superposition 6424,55
    have eq6669 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq6414 eq6542 -- forward demodulation 6542,6414
    have eq6966 (X0 X1 : G) : ((X0 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X0 := superpose eq6669 eq992 -- backward demodulation 992,6669
    have eq7090 (X0 X1 : G) : (finvL X0 X1) = (((finvL X0 X1) ◇ ((finvL X0 X1) ◇ X0)) ◇ X1) := superpose eq15 eq6966 -- superposition 6966,15
    have eq7650 (X0 X1 X2 : G) : (((X0 ◇ X1) ◇ X2) ◇ ((X1 ◇ (X1 ◇ X0)) ◇ X2)) = (sKf3 ◇ X1) := superpose eq6533 eq138 -- backward demodulation 138,6533
    have eq7652 (X0 X1 : G) : (sKf3 ◇ X1) = (X0 ◇ (X1 ◇ (finvL sKf3 X0))) := superpose eq6533 eq6422 -- backward demodulation 6422,6533
    have eq7666 (X0 X1 : G) : (sKf3 ◇ X1) = (X0 ◇ (X1 ◇ (sKf3 ◇ X0))) := superpose eq6533 eq7652 -- forward demodulation 7652,6533
    have eq7707 (X0 X1 X2 X3 : G) : ((X1 ◇ X3) ◇ ((((((finvL X1 X2) ◇ X1) ◇ X0) ◇ ((X1 ◇ X2) ◇ X0)) ◇ (((((finvL X1 X2) ◇ X1) ◇ X0) ◇ ((X1 ◇ X2) ◇ X0)) ◇ sKf3)) ◇ X3)) = X1 := superpose eq127 eq7650 -- superposition 7650,127
    have eq7790 (X0 X1 X2 X3 : G) : ((X1 ◇ X3) ◇ ((((((finvL X1 X2) ◇ X1) ◇ X0) ◇ ((X1 ◇ X2) ◇ X0)) ◇ ((((finvL X1 X2) ◇ X1) ◇ X0) ◇ ((X1 ◇ X2) ◇ X0))) ◇ X3)) = X1 := superpose eq6414 eq7707 -- forward demodulation 7707,6414
    have eq7833 (X1 X3 : G) : ((X1 ◇ X3) ◇ (sKf3 ◇ X3)) = X1 := superpose eq55 eq7790 -- forward demodulation 7790,55
    have eq8049 : sK1 = (sKf9 ◇ (sKf3 ◇ sKf8)) := superpose eq31 eq7833 -- superposition 7833,31
    have eq8091 : sKf5 = (sKf8 ◇ (sKf3 ◇ sKf7)) := superpose eq29 eq7833 -- superposition 7833,29
    have eq8129 (X0 : G) : ((X0 ◇ sK0) ◇ sKf4) = X0 := superpose eq21 eq7833 -- superposition 7833,21
    have eq8130 (X0 : G) : ((X0 ◇ sK1) ◇ sKf6) = X0 := superpose eq25 eq7833 -- superposition 7833,25
    have eq8369 : (sKf3 ◇ sKf8) = (finvL sKf9 sK1) := superpose eq8049 eq14 -- superposition 14,8049
    have eq8696 (X0 : G) : sKf4 = (finvL (X0 ◇ sK0) X0) := superpose eq8129 eq14 -- superposition 14,8129
    have eq8723 (X0 : G) : sKf6 = (finvL (X0 ◇ sK1) X0) := superpose eq8130 eq14 -- superposition 14,8130
    have eq9349 : (sKf7 ◇ sKf5) = (sKf3 ◇ sKf8) := superpose eq8091 eq7666 -- superposition 7666,8091
    have eq10533 : sKf9 = (sKf3 ◇ ((sKf3 ◇ (sKf3 ◇ sKf8)) ◇ sK1)) := superpose eq8369 eq6418 -- superposition 6418,8369
    have eq10538 : sKf9 = (sKf3 ◇ (sKf8 ◇ sK1)) := superpose eq6669 eq10533 -- forward demodulation 10533,6669
    have eq11251 (X0 : G) : sKf4 = (finvL (finvL X0 sK0) ((finvL X0 sK0) ◇ ((finvL X0 sK0) ◇ X0))) := superpose eq7090 eq8696 -- superposition 8696,7090
    have eq11253 (X0 : G) : sKf6 = (finvL (finvL X0 sK1) ((finvL X0 sK1) ◇ ((finvL X0 sK1) ◇ X0))) := superpose eq7090 eq8723 -- superposition 8723,7090
    have eq11260 (X0 : G) : sKf6 = ((finvL X0 sK1) ◇ X0) := superpose eq14 eq11253 -- forward demodulation 11253,14
    have eq11261 (X0 : G) : sKf4 = ((finvL X0 sK0) ◇ X0) := superpose eq14 eq11251 -- forward demodulation 11251,14
    have eq14005 (X0 : G) : (finvR X0 sKf6) = (finvL X0 sK1) := superpose eq11260 eq12 -- superposition 12,11260
    have eq17297 (X0 : G) : (sKf3 ◇ (sKf7 ◇ ((X0 ◇ (X0 ◇ (finvL X0 sK1))) ◇ sK2))) = X0 := superpose eq14005 eq408 -- backward demodulation 408,14005
    have eq17323 (X0 : G) : (sKf3 ◇ (sKf7 ◇ ((X0 ◇ sK1) ◇ sK2))) = X0 := superpose eq15 eq17297 -- forward demodulation 17297,15
    have eq17327 : (finvL sK1 sK0) = (sKf3 ◇ (sKf7 ◇ (sKf4 ◇ sK2))) := superpose eq11261 eq17323 -- superposition 17323,11261
    have eq17342 : (sKf3 ◇ (sKf7 ◇ sKf5)) = (finvL sK1 sK0) := superpose eq23 eq17327 -- forward demodulation 17327,23
    have eq17346 : (sKf3 ◇ (sKf3 ◇ sKf8)) = (finvL sK1 sK0) := superpose eq9349 eq17342 -- forward demodulation 17342,9349
    have eq17348 : sKf8 = (finvL sK1 sK0) := superpose eq6669 eq17346 -- forward demodulation 17346,6669
    have eq17349 : sKf4 = (sKf8 ◇ sK1) := superpose eq17348 eq11261 -- superposition 11261,17348
    have eq17365 : sKf9 = (sKf3 ◇ sKf4) := superpose eq17349 eq10538 -- backward demodulation 10538,17349
    have eq17387 : sK0 = sKf9 := superpose eq6540 eq17365 -- forward demodulation 17365,6540
    subsumption eq17387 eq32
  · intro a
    exact (carrier ⟨a⟩).elim

end HNAllLaws

#print axioms HNAllLaws.Equation48273390_implies_Equation42323216
#print axioms HNAllLaws.Equation73292531_implies_Equation42323216
