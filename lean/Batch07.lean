import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward

namespace HNAllLaws

theorem Equation73173204_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73173204 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X4 ◇ X5) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))) ◇ X5)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ X5) ◇ (X4 ◇ X5))))))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ (((X2 ◇ X2) ◇ X4) ◇ ((X0 ◇ X5) ◇ (X4 ◇ X5)))) ◇ X0))) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 : G) : ((X0 ◇ X2) ◇ (X3 ◇ X2)) = ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ ((((X0 ◇ X2) ◇ (X3 ◇ X2)) ◇ ((X0 ◇ X2) ◇ (X3 ◇ X2))) ◇ X3)) ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((((X1 ◇ X1) ◇ X6) ◇ ((X2 ◇ X7) ◇ (X6 ◇ X7))) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ X5) ◇ (X4 ◇ X5))))))) := superpose eq6 eq8 -- superposition 8,6
  have eq15 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((X1 ◇ X1) ◇ (X2 ◇ ((X3 ◇ X4) ◇ ((X0 ◇ ((X2 ◇ X9) ◇ ((X5 ◇ ((X0 ◇ X6) ◇ ((((X1 ◇ X1) ◇ X7) ◇ ((X5 ◇ X8) ◇ (X7 ◇ X8))) ◇ X6))) ◇ X9))) ◇ X4)))) = X3 := superpose eq8 eq8 -- superposition 8,8
  have eq16 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X4) ◇ ((((X1 ◇ X1) ◇ X5) ◇ (X0 ◇ (X5 ◇ (((X2 ◇ X2) ◇ X6) ◇ ((X0 ◇ X7) ◇ (X6 ◇ X7)))))) ◇ X4)))) = X3 := superpose eq6 eq8 -- superposition 8,6
  have eq21 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X6 ◇ X7) ◇ ((X2 ◇ ((X0 ◇ X3) ◇ ((((X1 ◇ X1) ◇ X4) ◇ ((X2 ◇ X5) ◇ (X4 ◇ X5))) ◇ X3))) ◇ X7)))) = X6 := superpose eq8 eq6 -- superposition 6,8
  have eq38 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X0))) := superpose eq6 eq9 -- superposition 9,6
  have eq50 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq38 eq38 -- superposition 38,38
  have eq123 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X1))) := superpose eq50 eq38 -- superposition 38,50
  have eq187 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq123 eq50 -- superposition 50,123
  have eq459 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ X1)) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)))) := superpose eq8 eq12 -- superposition 12,8
  have eq461 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq123 eq12 -- superposition 12,123
  have eq483 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq187 eq461 -- forward demodulation 461,187
  have eq484 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq123 eq459 -- forward demodulation 459,123
  have eq503 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq483 eq484 -- forward demodulation 484,483
  have eq516 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq483 eq503 -- forward demodulation 503,483
  have eq599 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X2 ◇ (X2 ◇ (X0 ◇ X0)))) := superpose eq516 eq12 -- superposition 12,516
  have eq628 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq516 eq7 -- superposition 7,516
  have eq693 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 : G) : (X3 ◇ X3) = ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X8) ◇ (X9 ◇ (X8 ◇ (((X2 ◇ X2) ◇ X10) ◇ ((X9 ◇ X11) ◇ (X10 ◇ X11)))))) ◇ (((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X4 ◇ (((X0 ◇ X0) ◇ X6) ◇ ((X5 ◇ X7) ◇ (X6 ◇ X7)))))))))) := superpose eq9 eq16 -- superposition 16,9
  have eq698 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X4) ◇ (X5 ◇ (X4 ◇ (((X2 ◇ X2) ◇ X6) ◇ ((X5 ◇ X7) ◇ (X6 ◇ X7)))))) ◇ X3)))) = X3 := superpose eq516 eq16 -- superposition 16,516
  have eq866 (X0 X3 X4 X5 X6 X7 : G) : (X3 ◇ X3) = (((X3 ◇ X3) ◇ X4) ◇ (X5 ◇ (X4 ◇ (((X0 ◇ X0) ◇ X6) ◇ ((X5 ◇ X7) ◇ (X6 ◇ X7)))))) := superpose eq698 eq693 -- forward demodulation 693,698
  have eq2577 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ X1)) = ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X0 ◇ (X1 ◇ X1)) ◇ (X0 ◇ (X1 ◇ X1))))) := superpose eq599 eq6 -- superposition 6,599
  have eq2616 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ (((X2 ◇ X2) ◇ (X0 ◇ X0)) ◇ ((X4 ◇ (X5 ◇ (X5 ◇ (X6 ◇ X6)))) ◇ (X0 ◇ X0)))) ◇ X4))) = X3 := superpose eq599 eq10 -- superposition 10,599
  have eq2619 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ (X2 ◇ (X2 ◇ (X3 ◇ X3)))) ◇ (X0 ◇ X0)) = ((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ ((((X1 ◇ (X2 ◇ (X2 ◇ (X3 ◇ X3)))) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ (X2 ◇ (X2 ◇ (X3 ◇ X3)))) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) ◇ X1)) := superpose eq599 eq11 -- superposition 11,599
  have eq2655 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ (X2 ◇ (X2 ◇ (X3 ◇ X3)))) ◇ (X0 ◇ X0)) = ((X4 ◇ X4) ◇ (((X4 ◇ X4) ◇ (((X1 ◇ (X2 ◇ (X2 ◇ (X3 ◇ X3)))) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ (X2 ◇ (X2 ◇ (X3 ◇ X3)))) ◇ (X0 ◇ X0)))) ◇ X1)) := superpose eq483 eq2619 -- forward demodulation 2619,483
  have eq2658 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ ((X2 ◇ X2) ◇ ((X4 ◇ (X5 ◇ (X5 ◇ (X6 ◇ X6)))) ◇ (X0 ◇ X0)))) ◇ X4))) = X3 := superpose eq483 eq2616 -- forward demodulation 2616,483
  have eq2682 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq6 eq2577 -- forward demodulation 2577,6
  have eq2711 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ (X2 ◇ (X2 ◇ (X3 ◇ X3)))) ◇ (X0 ◇ X0)) = ((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ X1)) := superpose eq483 eq2655 -- forward demodulation 2655,483
  have eq2713 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X3 ◇ ((X2 ◇ X2) ◇ ((X4 ◇ (X5 ◇ (X5 ◇ (X6 ◇ X6)))) ◇ (X0 ◇ X0)))) ◇ X4))) = X3 := superpose eq483 eq2658 -- forward demodulation 2658,483
  have eq2733 (X1 X2 X3 X4 : G) : (X1 ◇ (X2 ◇ (X2 ◇ (X3 ◇ X3)))) = ((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ X1)) := superpose eq2682 eq2711 -- forward demodulation 2711,2682
  have eq2734 (X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X3 ◇ ((X2 ◇ X2) ◇ (X4 ◇ (X5 ◇ (X5 ◇ (X6 ◇ X6)))))) ◇ X4))) = X3 := superpose eq2682 eq2713 -- forward demodulation 2713,2682
  have eq2741 (X1 X2 X4 : G) : (X1 ◇ (X2 ◇ X2)) = ((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ X1)) := superpose eq2682 eq2733 -- forward demodulation 2733,2682
  have eq2742 (X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X3 ◇ ((X2 ◇ X2) ◇ (X4 ◇ (X5 ◇ X5)))) ◇ X4))) = X3 := superpose eq2682 eq2734 -- forward demodulation 2734,2682
  have eq2746 (X1 X4 : G) : ((X4 ◇ X4) ◇ ((X4 ◇ X4) ◇ X1)) = X1 := superpose eq2682 eq2741 -- forward demodulation 2741,2682
  have eq2747 (X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X3 ◇ ((X2 ◇ X2) ◇ X4)) ◇ X4))) = X3 := superpose eq2682 eq2742 -- forward demodulation 2742,2682
  have eq2749 (X2 X3 X4 : G) : ((X3 ◇ ((X2 ◇ X2) ◇ X4)) ◇ X4) = X3 := superpose eq2746 eq2747 -- forward demodulation 2747,2746
  have eq3525 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X1) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (X3 ◇ (X2 ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X3 ◇ X6) ◇ (X5 ◇ X6))))))))) = X0 := superpose eq2682 eq16 -- superposition 16,2682
  have eq3535 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ ((X0 ◇ X3) ◇ ((((X1 ◇ X1) ◇ X4) ◇ ((X2 ◇ X5) ◇ (X4 ◇ X5))) ◇ X3))) := superpose eq2682 eq21 -- superposition 21,2682
  have eq3654 (X0 X1 X4 : G) : ((X1 ◇ X1) ◇ ((X4 ◇ X4) ◇ (X0 ◇ (X1 ◇ X1)))) = X0 := superpose eq866 eq3525 -- forward demodulation 3525,866
  have eq3710 (X0 X1 X4 : G) : ((X1 ◇ X1) ◇ ((X4 ◇ X4) ◇ X0)) = X0 := superpose eq2682 eq3654 -- forward demodulation 3654,2682
  have eq5389 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ ((X0 ◇ X3) ◇ ((X4 ◇ ((X2 ◇ X5) ◇ ((((X1 ◇ X1) ◇ X6) ◇ ((X4 ◇ X7) ◇ (X6 ◇ X7))) ◇ X5))) ◇ X3))) := superpose eq2682 eq15 -- superposition 15,2682
  have eq5504 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ ((X0 ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) := superpose eq3535 eq5389 -- forward demodulation 5389,3535
  have eq7459 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq2749 eq628 -- superposition 628,2749
  have eq7502 (X0 : G) : sK0 ≠ ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0)) := superpose eq5504 eq7459 -- forward demodulation 7459,5504
  subsumption eq7502 eq3710

theorem Equation42323216_implies_Equation73173204 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73173204 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73179688 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73179688 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73180065 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73180065 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73180415 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73180415 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73180442 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73180442 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation73180499_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73180499 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X0 ◇ X4) ◇ (X3 ◇ X4)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X6 ◇ X7) ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ X5) ◇ (X4 ◇ X5))) ◇ X7)))) = X6 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X4 ◇ X4) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ (X0 ◇ (X3 ◇ (((X5 ◇ X5) ◇ X6) ◇ ((X0 ◇ X7) ◇ (X6 ◇ X7))))))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ (((X5 ◇ X5) ◇ X6) ◇ ((X0 ◇ X7) ◇ (X6 ◇ X7)))) ◇ X0))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X5) ◇ (X4 ◇ X5)) = ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X0)) := superpose eq6 eq6 -- superposition 6,6
  have eq30 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X2) ◇ (((X0 ◇ X3) ◇ ((X4 ◇ X4) ◇ X3)) ◇ X2)) = ((X5 ◇ X5) ◇ (X0 ◇ X1)) := superpose eq6 eq11 -- superposition 11,6
  have eq31 (X0 X1 X2 X3 X4 X5 : G) : ((X3 ◇ X4) ◇ (X0 ◇ X4)) = ((X5 ◇ X5) ◇ (((X0 ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) ◇ X3)) := superpose eq11 eq11 -- superposition 11,11
  have eq37 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = ((X0 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq11 eq11 -- superposition 11,11
  have eq47 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X1)) ◇ X4) ◇ (X3 ◇ X4)) = X0 := superpose eq11 eq6 -- superposition 6,11
  have eq83 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X8 ◇ X8) ◇ (X5 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X5 ◇ X6) ◇ (X4 ◇ X6))))) ◇ X7)))) = X7 := superpose eq11 eq8 -- superposition 8,11
  have eq98 (X0 X1 X5 X7 X8 : G) : ((X8 ◇ X8) ◇ (X5 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X5) ◇ X7)))) = X7 := superpose eq6 eq83 -- forward demodulation 83,6
  have eq163 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ X0) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ X0))) := superpose eq37 eq7 -- superposition 7,37
  have eq252 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X1) = ((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ (X4 ◇ X4)) ◇ (X0 ◇ X0))) := superpose eq6 eq9 -- superposition 9,6
  have eq263 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq9 eq9 -- superposition 9,9
  have eq301 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X1 ◇ X2) ◇ ((X3 ◇ ((X4 ◇ X4) ◇ (((X5 ◇ X5) ◇ X6) ◇ ((X3 ◇ X7) ◇ (X6 ◇ X7))))) ◇ X2)) = ((X8 ◇ X8) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq9 eq11 -- superposition 11,9
  have eq322 (X0 X1 X2 X3 X8 : G) : ((X1 ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) = ((X8 ◇ X8) ◇ ((X0 ◇ X0) ◇ X1)) := superpose eq6 eq301 -- forward demodulation 301,6
  have eq329 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ X0) ◇ (X1 ◇ X0)) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X1 ◇ sK0)))) := superpose eq37 eq163 -- superposition 163,37
  have eq958 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X10 : G) : ((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ (X3 ◇ (((X5 ◇ X5) ◇ X6) ◇ ((X4 ◇ X7) ◇ (X6 ◇ X7)))))) ◇ ((X8 ◇ X8) ◇ ((X0 ◇ X0) ◇ X10)))) = X10 := superpose eq9 eq98 -- superposition 98,9
  have eq969 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ ((X0 ◇ X0) ◇ X4)))) = X4 := superpose eq263 eq98 -- superposition 98,263
  have eq971 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X3) = ((X2 ◇ X2) ◇ (X3 ◇ ((X4 ◇ X4) ◇ ((X0 ◇ X0) ◇ X1)))) := superpose eq47 eq98 -- superposition 98,47
  have eq1064 (X2 X4 : G) : (X4 ◇ (X2 ◇ X2)) = X4 := superpose eq971 eq969 -- forward demodulation 969,971
  have eq1066 (X2 X3 X4 X5 X6 X7 X10 : G) : (X10 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ (X3 ◇ (((X5 ◇ X5) ◇ X6) ◇ ((X4 ◇ X7) ◇ (X6 ◇ X7))))))) = X10 := superpose eq971 eq958 -- forward demodulation 958,971
  have eq1258 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ (X4 ◇ (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X4 ◇ sK0)))) := superpose eq252 eq329 -- superposition 329,252
  have eq1259 (X0 X1 X2 X3 X4 X6 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ ((X4 ◇ (X0 ◇ X0)) ◇ (X6 ◇ X6)))) = X4 := superpose eq252 eq10 -- superposition 10,252
  have eq1343 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) = ((X1 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ (X6 ◇ X6))) ◇ (X0 ◇ X0)) := superpose eq252 eq37 -- superposition 37,252
  have eq1354 (X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) = (X1 ◇ (((X4 ◇ X4) ◇ (X5 ◇ X5)) ◇ (X6 ◇ X6))) := superpose eq1064 eq1343 -- forward demodulation 1343,1064
  have eq1396 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ (X4 ◇ (X0 ◇ X0)))) = X4 := superpose eq1064 eq1259 -- forward demodulation 1259,1064
  have eq1397 (X0 X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ (X4 ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2)))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X4 ◇ sK0)))) := superpose eq1064 eq1258 -- forward demodulation 1258,1064
  have eq1521 (X1 X2 X3 X4 X5 : G) : ((X1 ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) = (X1 ◇ ((X4 ◇ X4) ◇ (X5 ◇ X5))) := superpose eq1064 eq1354 -- forward demodulation 1354,1064
  have eq1553 (X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X3)) ◇ X4)) = X4 := superpose eq1064 eq1396 -- forward demodulation 1396,1064
  have eq1554 (X0 X1 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ (X4 ◇ (X1 ◇ X1))) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X4 ◇ sK0)))) := superpose eq1064 eq1397 -- forward demodulation 1397,1064
  have eq1579 (X1 X2 X3 X4 : G) : ((X1 ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) = (X1 ◇ (X4 ◇ X4)) := superpose eq1064 eq1521 -- forward demodulation 1521,1064
  have eq1603 (X1 X2 X4 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X4)) = X4 := superpose eq1064 eq1553 -- forward demodulation 1553,1064
  have eq1604 (X0 X4 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ X4) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ (X4 ◇ sK0)))) := superpose eq1064 eq1554 -- forward demodulation 1554,1064
  have eq1617 (X1 X2 X3 : G) : ((X1 ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) = X1 := superpose eq1064 eq1579 -- forward demodulation 1579,1064
  have eq3121 (X0 X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ (X2 ◇ X1)) = ((X1 ◇ ((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ X3))) ◇ (X0 ◇ X0)) := superpose eq263 eq30 -- superposition 30,263
  have eq3746 (X1 X2 X3 X4 X5 : G) : ((X5 ◇ X5) ◇ (X2 ◇ X1)) = (X1 ◇ ((X2 ◇ X3) ◇ ((X4 ◇ X4) ◇ X3))) := superpose eq1064 eq3121 -- forward demodulation 3121,1064
  have eq3984 (X1 X2 X5 : G) : (X1 ◇ X2) = ((X5 ◇ X5) ◇ (X2 ◇ X1)) := superpose eq1617 eq3746 -- forward demodulation 3746,1617
  have eq4179 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X5 ◇ ((X4 ◇ X4) ◇ X3))) = ((X6 ◇ X6) ◇ (((X5 ◇ X7) ◇ ((X8 ◇ X8) ◇ X7)) ◇ (X2 ◇ X3))) := superpose eq322 eq31 -- superposition 31,322
  have eq5070 (X0 X1 X2 X3 X4 X5 X7 X8 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X5 ◇ ((X4 ◇ X4) ◇ X3))) = ((X2 ◇ X3) ◇ ((X5 ◇ X7) ◇ ((X8 ◇ X8) ◇ X7))) := superpose eq3984 eq4179 -- forward demodulation 4179,3984
  have eq5434 (X0 X1 X2 X3 X4 X5 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X5 ◇ ((X4 ◇ X4) ◇ X3))) = ((X2 ◇ X3) ◇ X5) := superpose eq1617 eq5070 -- forward demodulation 5070,1617
  have eq5677 (X2 X3 X4 X5 : G) : (X2 ◇ (X5 ◇ ((X4 ◇ X4) ◇ X3))) = ((X2 ◇ X3) ◇ X5) := superpose eq1603 eq5434 -- forward demodulation 5434,1603
  have eq6010 (X0 X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ (X3 ◇ (((X5 ◇ X5) ◇ X6) ◇ ((X4 ◇ X7) ◇ (X6 ◇ X7)))))) ◇ sK0)))) := superpose eq9 eq1604 -- superposition 1604,9
  have eq6060 (X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK1 ◇ (((((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ (X3 ◇ (((X5 ◇ X5) ◇ X6) ◇ ((X4 ◇ X7) ◇ (X6 ◇ X7)))))) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq3984 eq6010 -- forward demodulation 6010,3984
  have eq6091 (X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ ((sK1 ◇ sK1) ◇ ((((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ (X3 ◇ (((X5 ◇ X5) ◇ X6) ◇ ((X4 ◇ X7) ◇ (X6 ◇ X7)))))) ◇ sK0)) := superpose eq5677 eq6060 -- forward demodulation 6060,5677
  have eq6112 (X2 X3 X4 X5 X6 X7 : G) : sK0 ≠ (sK0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (X4 ◇ (X3 ◇ (((X5 ◇ X5) ◇ X6) ◇ ((X4 ◇ X7) ◇ (X6 ◇ X7))))))) := superpose eq3984 eq6091 -- forward demodulation 6091,3984
  subsumption eq6112 eq1066

theorem Equation42323216_implies_Equation73180499 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73180499 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation73186121_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73186121 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq11 (X0 X1 : G) : (((X0 ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) ◇ ((X0 ◇ X0) ◇ X1)) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq14 (X0 X1 X2 : G) : (((X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2)))) ◇ (X0 ◇ X0)) ◇ X0) = X1 := superpose eq6 eq11 -- superposition 11,6
  have eq18 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = ((((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ (X0 ◇ X0))) ◇ (X3 ◇ X3)) ◇ X3) := superpose eq6 eq14 -- superposition 14,6
  have eq29 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ (X0 ◇ X0)) ◇ X0) := superpose eq6 eq18 -- superposition 18,6
  have eq37 (X0 X2 : G) : ((X0 ◇ (X0 ◇ X0)) ◇ X0) = ((X2 ◇ (X2 ◇ X2)) ◇ X2) := superpose eq29 eq29 -- superposition 29,29
  have eq39 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := superpose eq29 eq29 -- superposition 29,29
  have eq99 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X2 ◇ (X0 ◇ X0)) ◇ X2) := superpose eq39 eq29 -- superposition 29,39
  have eq101 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0))) = X2 := superpose eq39 eq6 -- superposition 6,39
  have eq122 (X0 X1 X2 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq39 eq99 -- superposition 99,39
  have eq153 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq99 eq6 -- superposition 6,99
  have eq226 (X0 X1 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)) = X1 := superpose eq122 eq11 -- superposition 11,122
  have eq287 (X0 X2 : G) : ((X0 ◇ (X0 ◇ X0)) ◇ X0) = (((X0 ◇ (X0 ◇ X0)) ◇ X0) ◇ (X2 ◇ X2)) := superpose eq29 eq153 -- superposition 153,29
  have eq348 (X0 X2 : G) : (((X0 ◇ (X0 ◇ X0)) ◇ X0) ◇ ((X2 ◇ X2) ◇ X2)) = X2 := superpose eq29 eq226 -- superposition 226,29
  have eq354 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) = X2 := superpose eq39 eq226 -- superposition 226,39
  have eq357 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = ((X1 ◇ X1) ◇ X0) := superpose eq226 eq226 -- superposition 226,226
  have eq414 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((X2 ◇ X2) ◇ X0) := superpose eq354 eq226 -- superposition 226,354
  have eq793 (X0 X1 : G) : (X1 ◇ (X1 ◇ X1)) = ((((X0 ◇ (X0 ◇ X0)) ◇ X0) ◇ ((((X1 ◇ (X1 ◇ X1)) ◇ (X1 ◇ (X1 ◇ X1))) ◇ X1) ◇ (((X1 ◇ (X1 ◇ X1)) ◇ (X1 ◇ (X1 ◇ X1))) ◇ X1))) ◇ (((X1 ◇ (X1 ◇ X1)) ◇ (X1 ◇ (X1 ◇ X1))) ◇ X1)) := superpose eq37 eq11 -- superposition 11,37
  have eq799 (X0 X1 : G) : (X1 ◇ (X1 ◇ X1)) = ((((X0 ◇ (X0 ◇ X0)) ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1))) ◇ ((X1 ◇ X1) ◇ X1)) := superpose eq357 eq793 -- forward demodulation 793,357
  have eq814 (X0 X1 : G) : (X1 ◇ (X1 ◇ X1)) = (((X0 ◇ (X0 ◇ X0)) ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)) := superpose eq287 eq799 -- forward demodulation 799,287
  have eq816 (X1 : G) : (X1 ◇ (X1 ◇ X1)) = X1 := superpose eq348 eq814 -- forward demodulation 814,348
  have eq826 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq39 eq816 -- superposition 816,39
  have eq920 (X0 X1 X2 : G) : ((X1 ◇ X0) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X1))) = X2 := superpose eq826 eq6 -- superposition 6,826
  have eq921 (X0 X1 : G) : ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X0 := superpose eq826 eq11 -- superposition 11,826
  have eq1011 (X0 X1 X2 : G) : ((X2 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X2 := superpose eq414 eq921 -- superposition 921,414
  have eq1016 (X0 X1 X2 : G) : ((X1 ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) = X1 := superpose eq354 eq921 -- superposition 921,354
  have eq2047 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (((X3 ◇ X3) ◇ X3) ◇ (((((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)))) = X3 := superpose eq101 eq6 -- superposition 6,101
  have eq2062 (X0 X2 X3 : G) : (X0 ◇ (((X3 ◇ X3) ◇ X3) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X2)))) = X3 := superpose eq1011 eq2047 -- forward demodulation 2047,1011
  have eq2107 (X0 X3 : G) : (X0 ◇ (((X3 ◇ X3) ◇ X3) ◇ ((X0 ◇ X0) ◇ X0))) = X3 := superpose eq826 eq2062 -- forward demodulation 2062,826
  have eq6035 (X0 X1 X2 : G) : (X2 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X2))) = X1 := superpose eq414 eq2107 -- superposition 2107,414
  have eq9791 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X2)) = ((X2 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2)))) := superpose eq1016 eq920 -- superposition 920,1016
  have eq9881 (X0 X1 X2 : G) : (X2 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X2)) := superpose eq826 eq9791 -- forward demodulation 9791,826
  have eq10297 (X0 X1 X2 : G) : ((X2 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X2 := superpose eq9881 eq1016 -- superposition 1016,9881
  have eq10799 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = ((X0 ◇ X2) ◇ (((X0 ◇ X1) ◇ (X2 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X2 ◇ X1)))) := superpose eq10297 eq6 -- superposition 6,10297
  have eq10852 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = (X0 ◇ X2) := superpose eq826 eq10799 -- forward demodulation 10799,826
  have eq11332 : sK0 ≠ (sK1 ◇ (((sK1 ◇ sK1) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq10852 eq7 -- superposition 7,10852
  subsumption eq11332 eq6035

theorem Equation42323216_implies_Equation73186121 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73186121 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation73198517_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73198517 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ (((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ X4) ◇ (((((X1 ◇ X1) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))) ◇ X5) ◇ ((X1 ◇ X2) ◇ X5)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X0) ◇ ((X1 ◇ X3) ◇ (X1 ◇ X3))) = ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4)))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ (((X1 ◇ X1) ◇ X4) ◇ (X0 ◇ (X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X3 ◇ X5) ◇ (X2 ◇ X5))))))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 : G) : (((X0 ◇ X1) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) ◇ (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ X1)) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq21 (X0 X1 X2 X3 X5 X6 : G) : ((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3)))) = ((X0 ◇ X5) ◇ (X2 ◇ ((X5 ◇ X6) ◇ (X0 ◇ X6)))) := superpose eq9 eq9 -- superposition 9,9
  have eq32 (X0 X1 X2 X3 : G) : ((((X2 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X0 ◇ X2)) ◇ (((X2 ◇ X1) ◇ X3) ◇ ((X2 ◇ X1) ◇ X3))) = (((X2 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X1)) := superpose eq6 eq9 -- superposition 9,6
  have eq44 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((X0 ◇ X4) ◇ (X0 ◇ X4))) = ((X0 ◇ X3) ◇ ((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X2) ◇ (X0 ◇ X2))) ◇ ((X3 ◇ X5) ◇ (X0 ◇ X5)))) := superpose eq9 eq6 -- superposition 6,9
  have eq45 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) ◇ ((X0 ◇ X2) ◇ (X0 ◇ X2))) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq145 (X0 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) = X0 := superpose eq6 eq12 -- superposition 12,6
  have eq263 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ ((X2 ◇ X3) ◇ (((X2 ◇ X2) ◇ X1) ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4))))) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X0 ◇ X0))) = X5 := superpose eq8 eq10 -- superposition 10,8
  have eq271 (X0 X1 X2 X7 X8 : G) : ((X1 ◇ X7) ◇ (X2 ◇ ((X7 ◇ X8) ◇ (X1 ◇ X8)))) = (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X0)) := superpose eq8 eq9 -- superposition 9,8
  have eq283 (X0 X1 X5 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X5) ◇ (X0 ◇ X0))) = X5 := superpose eq6 eq263 -- forward demodulation 263,6
  have eq293 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X1))) := superpose eq145 eq283 -- superposition 283,145
  have eq298 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (((X0 ◇ X0) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)))) = X1 := superpose eq9 eq283 -- superposition 283,9
  have eq305 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X0) := superpose eq283 eq6 -- superposition 6,283
  have eq308 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq283 eq145 -- superposition 145,283
  have eq344 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ (X0 ◇ X0)) ◇ X0) := superpose eq308 eq305 -- forward demodulation 305,308
  have eq349 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2))) ◇ (((X0 ◇ X0) ◇ X3) ◇ ((X0 ◇ X0) ◇ X3)))) = X1 := superpose eq308 eq298 -- forward demodulation 298,308
  have eq351 (X0 X1 : G) : ((X0 ◇ X0) ◇ (X0 ◇ (X1 ◇ X1))) = ((X0 ◇ X0) ◇ X0) := superpose eq308 eq293 -- forward demodulation 293,308
  have eq355 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = X1 := superpose eq283 eq349 -- forward demodulation 349,283
  have eq551 (X0 X1 X2 : G) : (X0 ◇ X0) = ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2)))) := superpose eq308 eq6 -- superposition 6,308
  have eq644 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X3) ◇ (X0 ◇ X3)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2))))) ◇ (((X0 ◇ X0) ◇ X4) ◇ ((X0 ◇ X0) ◇ X4))) := superpose eq9 eq45 -- superposition 45,9
  have eq667 (X0 X1 : G) : (((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X1)) ◇ (X0 ◇ X0)) = X1 := superpose eq308 eq45 -- superposition 45,308
  have eq678 (X0 X1 X2 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) ◇ (X1 ◇ X1)) ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0))) ◇ X2) ◇ ((X1 ◇ X1) ◇ X0))) = X2 := superpose eq45 eq10 -- superposition 10,45
  have eq714 (X0 X1 X2 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) ◇ (X1 ◇ X1)) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ ((X1 ◇ X1) ◇ X0))) = X2 := superpose eq355 eq678 -- forward demodulation 678,355
  have eq727 (X0 X1 X2 X3 : G) : ((X0 ◇ X3) ◇ (X0 ◇ X3)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2))))) ◇ (X0 ◇ X0)) := superpose eq355 eq644 -- forward demodulation 644,355
  have eq729 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0)) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X0))) = X2 := superpose eq308 eq714 -- forward demodulation 714,308
  have eq734 (X0 X3 : G) : ((X0 ◇ X3) ◇ (X0 ◇ X3)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq551 eq727 -- forward demodulation 727,551
  have eq736 (X0 X1 X2 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X0))) = X2 := superpose eq667 eq729 -- forward demodulation 729,667
  have eq739 (X0 X3 : G) : ((X0 ◇ X3) ◇ (X0 ◇ X3)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq308 eq734 -- forward demodulation 734,308
  have eq741 (X0 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X3) ◇ (X0 ◇ X3)) := superpose eq308 eq739 -- forward demodulation 739,308
  have eq742 (X0 X3 : G) : (X0 ◇ X0) = ((X0 ◇ X3) ◇ (X0 ◇ X3)) := superpose eq308 eq741 -- forward demodulation 741,308
  have eq764 (X0 : G) : (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0)) = (X0 ◇ (X0 ◇ X0)) := superpose eq344 eq12 -- superposition 12,344
  have eq781 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq12 eq764 -- forward demodulation 764,12
  have eq1043 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (X3 ◇ (((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)))) = ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X3) ◇ (X5 ◇ X5)) := superpose eq283 eq271 -- superposition 271,283
  have eq1132 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : ((X1 ◇ X2) ◇ (((((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ X0) ◇ (((((X3 ◇ X3) ◇ (X1 ◇ X1)) ◇ ((X4 ◇ X5) ◇ (X3 ◇ X5))) ◇ X6) ◇ ((X3 ◇ X4) ◇ X6))) ◇ ((X2 ◇ X7) ◇ (X1 ◇ X7)))) = (X0 ◇ (X8 ◇ X8)) := superpose eq8 eq271 -- superposition 271,8
  have eq1133 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X3 ◇ X3)) = ((X0 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2)))) := superpose eq781 eq271 -- superposition 271,781
  have eq1235 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X3) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2)))) ◇ (X4 ◇ X4))) := superpose eq271 eq283 -- superposition 283,271
  have eq1263 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ X2) = ((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3)))) := superpose eq271 eq781 -- superposition 781,271
  have eq1346 (X0 X3 X4 : G) : (X3 ◇ X3) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X4 ◇ X4))) := superpose eq551 eq1235 -- forward demodulation 1235,551
  have eq1413 (X0 X3 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X3 ◇ X3)) := superpose eq6 eq1133 -- forward demodulation 1133,6
  have eq1414 (X0 X1 X3 X4 X5 X6 X8 : G) : ((X1 ◇ X1) ◇ ((((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ X0) ◇ (((((X3 ◇ X3) ◇ (X1 ◇ X1)) ◇ ((X4 ◇ X5) ◇ (X3 ◇ X5))) ◇ X6) ◇ ((X3 ◇ X4) ◇ X6)))) = (X0 ◇ (X8 ◇ X8)) := superpose eq1263 eq1132 -- forward demodulation 1132,1263
  have eq1482 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ (X3 ◇ (((((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2)) ◇ X4) ◇ ((X1 ◇ X1) ◇ X4)))) = (((X1 ◇ X1) ◇ X3) ◇ (X5 ◇ X5)) := superpose eq742 eq1043 -- forward demodulation 1043,742
  have eq1524 (X0 X3 : G) : (X3 ◇ X3) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) := superpose eq351 eq1346 -- forward demodulation 1346,351
  have eq1568 (X0 X8 : G) : (X0 ◇ (X8 ◇ X8)) = X0 := superpose eq8 eq1414 -- forward demodulation 1414,8
  have eq1610 (X0 X1 X2 X3 X5 : G) : (((X1 ◇ X1) ◇ X3) ◇ (X5 ◇ X5)) = (X0 ◇ (X3 ◇ (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X2)))) := superpose eq355 eq1482 -- forward demodulation 1482,355
  have eq1632 (X0 X3 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (X3 ◇ X3) := superpose eq1413 eq1524 -- forward demodulation 1524,1413
  have eq1683 (X0 X1 X3 X5 : G) : (((X1 ◇ X1) ◇ X3) ◇ (X5 ◇ X5)) = (X0 ◇ (X3 ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq1568 eq1610 -- forward demodulation 1610,1568
  have eq1699 (X0 X3 : G) : (X0 ◇ X0) = (X3 ◇ X3) := superpose eq742 eq1632 -- forward demodulation 1632,742
  have eq1738 (X0 X1 X3 : G) : ((X1 ◇ X1) ◇ X3) = (X0 ◇ (X3 ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq1568 eq1683 -- forward demodulation 1683,1568
  have eq1999 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ (X0 ◇ X0)) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X0 ◇ X0))))) = ((X1 ◇ X3) ◇ (X2 ◇ ((X3 ◇ X4) ◇ (X1 ◇ X4)))) := superpose eq308 eq21 -- superposition 21,308
  have eq2545 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = ((X1 ◇ (X0 ◇ X0)) ◇ (X2 ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X0 ◇ X0))))) := superpose eq1263 eq1999 -- forward demodulation 1999,1263
  have eq2781 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X2) = ((X1 ◇ X1) ◇ X2) := superpose eq1738 eq2545 -- forward demodulation 2545,1738
  have eq3128 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1699 eq7 -- superposition 7,1699
  have eq7637 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X3) ◇ (X0 ◇ X3))) = ((X0 ◇ (X2 ◇ X2)) ◇ (X2 ◇ (X1 ◇ X1))) := superpose eq1568 eq32 -- superposition 32,1568
  have eq7664 (X0 X2 X3 : G) : (((X0 ◇ X0) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X3) ◇ (X0 ◇ X3))) = ((X0 ◇ (X2 ◇ X2)) ◇ X2) := superpose eq1568 eq7637 -- forward demodulation 7637,1568
  have eq7699 (X0 X2 X3 : G) : (X0 ◇ X2) = (((X0 ◇ X0) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X3) ◇ (X0 ◇ X3))) := superpose eq1568 eq7664 -- forward demodulation 7664,1568
  have eq7732 (X0 X2 : G) : (X0 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X0)) := superpose eq1568 eq7699 -- forward demodulation 7699,1568
  have eq7800 (X0 X1 X2 : G) : (((X0 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X1)) = ((((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1))) := superpose eq7732 eq32 -- superposition 32,7732
  have eq7829 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X2 ◇ X2) ◇ (X1 ◇ X0)) := superpose eq7732 eq2781 -- superposition 2781,7732
  have eq7967 (X0 X1 X2 : G) : (((X0 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X1)) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (X2 ◇ X0)) := superpose eq1568 eq7800 -- forward demodulation 7800,1568
  have eq8014 (X0 X1 X2 : G) : (X0 ◇ X2) = (((X0 ◇ X1) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X1)) := superpose eq7829 eq7967 -- forward demodulation 7967,7829
  have eq8031 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (X2 ◇ X1)) = (X0 ◇ X2) := superpose eq1568 eq8014 -- forward demodulation 8014,1568
  have eq8255 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X1) ◇ ((((X0 ◇ X0) ◇ ((X0 ◇ X2) ◇ (X0 ◇ X2))) ◇ ((X0 ◇ X3) ◇ (X0 ◇ X3))) ◇ ((X1 ◇ X4) ◇ (X0 ◇ X4)))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X1) ◇ ((((X0 ◇ X0) ◇ ((X0 ◇ X2) ◇ (X0 ◇ X2))) ◇ ((X0 ◇ X3) ◇ (X0 ◇ X3))) ◇ ((X1 ◇ X4) ◇ (X0 ◇ X4)))) ◇ sK1) ◇ sK2))) := superpose eq44 eq3128 -- superposition 3128,44
  have eq8266 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X1) ◇ ((((X0 ◇ X0) ◇ ((X0 ◇ X2) ◇ (X0 ◇ X2))) ◇ ((X0 ◇ X3) ◇ (X0 ◇ X3))) ◇ ((X1 ◇ X4) ◇ (X0 ◇ X4)))) ◇ sK0) ◇ (((X0 ◇ X1) ◇ ((((X0 ◇ X0) ◇ ((X0 ◇ X2) ◇ (X0 ◇ X2))) ◇ ((X0 ◇ X3) ◇ (X0 ◇ X3))) ◇ ((X1 ◇ X4) ◇ (X0 ◇ X4)))) ◇ sK1))) := superpose eq8031 eq8255 -- forward demodulation 8255,8031
  have eq8293 (X0 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ ((X0 ◇ X2) ◇ (X0 ◇ X2))) ◇ ((X0 ◇ X3) ◇ (X0 ◇ X3)))) ◇ sK0) ◇ (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ ((X0 ◇ X2) ◇ (X0 ◇ X2))) ◇ ((X0 ◇ X3) ◇ (X0 ◇ X3)))) ◇ sK1))) := superpose eq1263 eq8266 -- forward demodulation 8266,1263
  have eq8307 (X0 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X2) ◇ (X0 ◇ X2)) ◇ sK0) ◇ (((X0 ◇ X2) ◇ (X0 ◇ X2)) ◇ sK1))) := superpose eq6 eq8293 -- forward demodulation 8293,6
  subsumption eq8307 eq736

theorem Equation42323216_implies_Equation73198517 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73198517 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation73210913_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73210913 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : (X0 ◇ ((((((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) ◇ X4) ◇ (((((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))) ◇ X5) ◇ ((X1 ◇ X2) ◇ X5)))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : (((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3))) = ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4)))) := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ ((((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X4) ◇ (X0 ◇ (X1 ◇ (((X3 ◇ X3) ◇ X0) ◇ ((X3 ◇ X5) ◇ (X2 ◇ X5))))))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 : G) : (((X1 ◇ X2) ◇ X3) ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ (((X2 ◇ X2) ◇ X0) ◇ ((X2 ◇ X5) ◇ (X1 ◇ X5)))) ◇ X0))) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 : G) : (((X0 ◇ X1) ◇ (X0 ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1)) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq24 (X0 X1 X2 X3 : G) : ((X2 ◇ (X0 ◇ X0)) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X0) ◇ (((X0 ◇ X0) ◇ X3) ◇ (X2 ◇ X3)))) = (X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq12 eq9 -- superposition 9,12
  have eq56 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3))))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq78 (X0 X1 : G) : (X0 ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) = X0 := superpose eq6 eq24 -- forward demodulation 24,6
  have eq80 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq6 eq78 -- superposition 78,6
  have eq81 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq12 eq78 -- superposition 78,12
  have eq84 (X0 : G) : (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq78 eq78 -- superposition 78,78
  have eq149 (X0 X1 X2 X3 X4 : G) : (((X4 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2))) ◇ ((X0 ◇ X3) ◇ (X4 ◇ X3)))) = X1 := superpose eq6 eq11 -- superposition 11,6
  have eq152 (X0 X1 X2 X3 : G) : (((X1 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X3) ◇ (X1 ◇ X3)))) ◇ X2))) ◇ (X1 ◇ X1)) ◇ X0) = X1 := superpose eq11 eq12 -- superposition 12,11
  have eq172 (X0 X1 X2 X3 : G) : ((X1 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X3) ◇ (X1 ◇ X3)))) ◇ X2))) ◇ X0) = X1 := superpose eq80 eq152 -- forward demodulation 152,80
  have eq174 (X0 X1 X2 X3 X4 : G) : (((X4 ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((X0 ◇ X3) ◇ (X4 ◇ X3)))) = X1 := superpose eq81 eq149 -- forward demodulation 149,81
  have eq216 (X0 X1 X2 : G) : ((X1 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X2 ◇ X2))) ◇ X0) = X1 := superpose eq6 eq172 -- forward demodulation 172,6
  have eq217 (X0 X1 X2 X3 X4 : G) : ((X4 ◇ X0) ◇ (((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) ◇ ((X0 ◇ X3) ◇ (X4 ◇ X3)))) = X1 := superpose eq80 eq174 -- forward demodulation 174,80
  have eq240 (X0 X1 : G) : ((X1 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) ◇ X0) = X1 := superpose eq80 eq216 -- forward demodulation 216,80
  have eq241 (X1 X2 : G) : ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) = X1 := superpose eq6 eq217 -- forward demodulation 217,6
  have eq245 (X0 X1 : G) : ((X1 ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0) = X1 := superpose eq81 eq240 -- forward demodulation 240,81
  have eq255 (X0 X1 X3 X4 : G) : ((X0 ◇ X0) ◇ X1) = ((X3 ◇ X0) ◇ (X1 ◇ ((X0 ◇ X4) ◇ (X3 ◇ X4)))) := superpose eq80 eq9 -- superposition 9,80
  have eq269 (X0 X1 X2 X3 : G) : (X0 ◇ X1) = (((X1 ◇ X1) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2))) ◇ ((X1 ◇ X3) ◇ (X1 ◇ X3))) := superpose eq80 eq9 -- superposition 9,80
  have eq311 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X1 ◇ X1) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2))) := superpose eq80 eq269 -- forward demodulation 269,80
  have eq349 (X0 X1 X2 X3 X4 X5 X6 : G) : ((X1 ◇ X4) ◇ (X1 ◇ X4)) = ((X3 ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2)))) ◇ (X5 ◇ (X3 ◇ (((X1 ◇ X1) ◇ X5) ◇ ((X1 ◇ X6) ◇ (X1 ◇ X6))))))) := superpose eq9 eq10 -- superposition 10,9
  have eq394 (X0 X1 X2 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((X1 ◇ (X1 ◇ X1)) ◇ X1)) ◇ (((((X1 ◇ (X1 ◇ X1)) ◇ X1) ◇ ((X1 ◇ (X1 ◇ X1)) ◇ X1)) ◇ X2) ◇ X0)) = X2 := superpose eq6 eq10 -- superposition 10,6
  have eq448 (X0 X1 X2 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (X1 ◇ X1)) ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) ◇ X0)) = X2 := superpose eq80 eq394 -- forward demodulation 394,80
  have eq480 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X4) ◇ (X1 ◇ X4)) = ((X3 ◇ (X1 ◇ X1)) ◇ (((X0 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X2) ◇ (X0 ◇ X2)))) ◇ (X5 ◇ (X3 ◇ ((X1 ◇ X1) ◇ X5))))) := superpose eq80 eq349 -- forward demodulation 349,80
  have eq509 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) = X2 := superpose eq81 eq448 -- forward demodulation 448,81
  have eq527 (X1 X3 X4 X5 : G) : ((X1 ◇ X4) ◇ (X1 ◇ X4)) = ((X3 ◇ (X1 ◇ X1)) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X5 ◇ (X3 ◇ ((X1 ◇ X1) ◇ X5))))) := superpose eq255 eq480 -- forward demodulation 480,255
  have eq546 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X0)) = X2 := superpose eq80 eq509 -- forward demodulation 509,80
  have eq550 (X1 X3 X4 X5 : G) : ((X1 ◇ X4) ◇ (X1 ◇ X4)) = ((X3 ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X5 ◇ (X3 ◇ ((X1 ◇ X1) ◇ X5))))) := superpose eq81 eq527 -- forward demodulation 527,81
  have eq559 (X1 X3 X4 X5 : G) : ((X1 ◇ X4) ◇ (X1 ◇ X4)) = (X3 ◇ ((X1 ◇ X1) ◇ (X5 ◇ (X3 ◇ ((X1 ◇ X1) ◇ X5))))) := superpose eq80 eq550 -- forward demodulation 550,80
  have eq671 (X0 X1 X2 X3 X4 X5 : G) : (X4 ◇ X4) = (X1 ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X2) ◇ (X3 ◇ X2))) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X2) ◇ (X3 ◇ X2)))) ◇ (((((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X2) ◇ (X3 ◇ X2))) ◇ X5) ◇ ((X3 ◇ X0) ◇ X5)))) := superpose eq80 eq8 -- superposition 8,80
  have eq750 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((((X3 ◇ X3) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ (((X3 ◇ X3) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4)))) ◇ X0) ◇ (((((X3 ◇ X3) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ X6) ◇ ((X5 ◇ X3) ◇ X6))) = ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X7) ◇ (X1 ◇ X7)))) := superpose eq8 eq6 -- superposition 6,8
  have eq791 (X0 X2 X3 X4 X5 X6 : G) : ((X2 ◇ X2) ◇ X0) = ((((((X3 ◇ X3) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ (((X3 ◇ X3) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4)))) ◇ X0) ◇ (((((X3 ◇ X3) ◇ (X2 ◇ X2)) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ X6) ◇ ((X5 ◇ X3) ◇ X6))) := superpose eq255 eq750 -- forward demodulation 750,255
  have eq840 (X0 X1 X2 X3 X4 : G) : (X4 ◇ X4) = (X1 ◇ ((X3 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X2) ◇ (X3 ◇ X2))))) := superpose eq311 eq671 -- forward demodulation 671,311
  have eq858 (X0 X2 X3 X4 X5 X6 : G) : ((X2 ◇ X2) ◇ X0) = (((((X3 ◇ X3) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ ((X3 ◇ X3) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4)))) ◇ X0) ◇ ((((X3 ◇ X3) ◇ ((X3 ◇ X4) ◇ (X5 ◇ X4))) ◇ X6) ◇ ((X5 ◇ X3) ◇ X6))) := superpose eq80 eq791 -- forward demodulation 791,80
  have eq887 (X1 X4 : G) : (X1 ◇ X1) = (X4 ◇ X4) := superpose eq6 eq840 -- forward demodulation 840,6
  have eq900 (X0 X2 X3 X5 X6 : G) : ((X2 ◇ X2) ◇ X0) = ((((X5 ◇ X3) ◇ (X5 ◇ X3)) ◇ X0) ◇ (((X5 ◇ X3) ◇ X6) ◇ ((X5 ◇ X3) ◇ X6))) := superpose eq311 eq858 -- forward demodulation 858,311
  have eq914 (X0 X2 X3 X5 : G) : ((X2 ◇ X2) ◇ X0) = (((X5 ◇ X3) ◇ (X5 ◇ X3)) ◇ X0) := superpose eq80 eq900 -- forward demodulation 900,80
  have eq1030 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq887 eq7 -- superposition 7,887
  have eq1049 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X2) ◇ (((X0 ◇ X0) ◇ X3) ◇ ((X2 ◇ X4) ◇ (X1 ◇ X4)))) = X3 := superpose eq887 eq6 -- superposition 6,887
  have eq1058 (X0 X1 X2 : G) : ((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = X1 := superpose eq887 eq241 -- superposition 241,887
  have eq1070 (X0 X2 X3 : G) : ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X3)) = X3 := superpose eq255 eq1049 -- forward demodulation 1049,255
  have eq1181 (X0 X1 X2 : G) : ((X1 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X2) = X1 := superpose eq887 eq245 -- superposition 245,887
  have eq1298 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X6) ◇ ((((((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3))) ◇ (((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3)))) ◇ X0) ◇ (((((X2 ◇ X2) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3))) ◇ X5) ◇ ((X4 ◇ X2) ◇ X5))))) = X6 := superpose eq8 eq546 -- superposition 546,8
  have eq1334 (X0 X1 X2 X3 X4 : G) : (X1 ◇ (((X3 ◇ X3) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ X0)) ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4)))) = ((X1 ◇ (X2 ◇ X3)) ◇ X0) := superpose eq546 eq10 -- superposition 10,546
  have eq1409 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ (X2 ◇ X3)) ◇ X0) = (X1 ◇ (X0 ◇ ((X3 ◇ X4) ◇ (X2 ◇ X4)))) := superpose eq1070 eq1334 -- forward demodulation 1334,1070
  have eq1433 (X0 X1 X2 X3 X4 X5 X6 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X6) ◇ (((((X2 ◇ X2) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3))) ◇ ((X2 ◇ X2) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3)))) ◇ X0) ◇ ((((X2 ◇ X2) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3))) ◇ X5) ◇ ((X4 ◇ X2) ◇ X5))))) = X6 := superpose eq80 eq1298 -- forward demodulation 1298,80
  have eq1469 (X0 X1 X2 X3 X4 X6 : G) : (X0 ◇ ((((X1 ◇ X1) ◇ X6) ◇ ((X4 ◇ X2) ◇ ((X2 ◇ X2) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3))))) ◇ ((((X2 ◇ X2) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3))) ◇ ((X2 ◇ X2) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3)))) ◇ X0))) = X6 := superpose eq1409 eq1433 -- forward demodulation 1433,1409
  have eq1486 (X0 X1 X2 X3 X4 X6 : G) : (X0 ◇ ((((X1 ◇ X1) ◇ X6) ◇ ((X4 ◇ X2) ◇ ((X2 ◇ X2) ◇ ((X2 ◇ X3) ◇ (X4 ◇ X3))))) ◇ ((X2 ◇ X2) ◇ X0))) = X6 := superpose eq1058 eq1469 -- forward demodulation 1469,1058
  have eq1491 (X0 X1 X2 X6 : G) : (X0 ◇ ((((X1 ◇ X1) ◇ X6) ◇ ((X2 ◇ X2) ◇ (X2 ◇ X2))) ◇ ((X2 ◇ X2) ◇ X0))) = X6 := superpose eq255 eq1486 -- forward demodulation 1486,255
  have eq1495 (X0 X1 X2 X6 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X6) ◇ ((X2 ◇ X2) ◇ X0))) = X6 := superpose eq80 eq1491 -- forward demodulation 1491,80
  have eq1670 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((X2 ◇ X2) ◇ X1) := superpose eq914 eq914 -- superposition 914,914
  have eq1809 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ sK1) ◇ sK2))) := superpose eq914 eq1030 -- superposition 1030,914
  have eq2317 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq914 eq1809 -- superposition 1809,914
  have eq3363 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ (X2 ◇ (X0 ◇ (X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))))))) = X2 := superpose eq84 eq56 -- superposition 56,84
  have eq3403 (X0 X1 : G) : ((X0 ◇ (X1 ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ (X0 ◇ X0)) ◇ X0)) := superpose eq12 eq56 -- superposition 56,12
  have eq3416 (X0 X1 X2 X3 : G) : (X0 ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X3) ◇ (X2 ◇ X3)))) = ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ X0)) := superpose eq245 eq56 -- superposition 56,245
  have eq3533 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ X0)) = ((X0 ◇ (X2 ◇ X1)) ◇ (X0 ◇ X0)) := superpose eq1409 eq3416 -- forward demodulation 3416,1409
  have eq3541 (X0 X1 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X0)) := superpose eq80 eq3403 -- forward demodulation 3403,80
  have eq3580 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ (X2 ◇ ((X0 ◇ (X0 ◇ X0)) ◇ X1)))) = X2 := superpose eq1409 eq3363 -- forward demodulation 3363,1409
  have eq3660 (X0 X1 X2 : G) : (X0 ◇ (X2 ◇ X1)) = ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ X0)) := superpose eq80 eq3533 -- forward demodulation 3533,80
  have eq3665 (X0 X1 : G) : ((X0 ◇ X1) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (X1 ◇ X0)) := superpose eq81 eq3541 -- forward demodulation 3541,81
  have eq3687 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X0) ◇ (X2 ◇ (X0 ◇ X1)))) = X2 := superpose eq80 eq3580 -- forward demodulation 3580,80
  have eq3738 (X0 X1 : G) : (X0 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X0)) := superpose eq80 eq3665 -- forward demodulation 3665,80
  have eq3746 (X0 X1 X2 : G) : ((X2 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X2 := superpose eq3660 eq3687 -- forward demodulation 3687,3660
  have eq4874 (X0 X1 X2 : G) : (X0 ◇ X1) = ((X2 ◇ X2) ◇ (X1 ◇ X0)) := superpose eq3738 eq1670 -- superposition 1670,3738
  have eq5797 (X0 X1 X2 X3 : G) : (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))) = ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ X0)) := superpose eq3746 eq56 -- superposition 56,3746
  have eq5831 (X0 X1 X2 X3 : G) : (X0 ◇ (X2 ◇ X1)) = (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3))) := superpose eq3660 eq5797 -- forward demodulation 5797,3660
  have eq6853 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2))))) ◇ sK1) ◇ sK2))) := superpose eq559 eq2317 -- superposition 2317,559
  have eq6938 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ ((X0 ◇ ((X1 ◇ X1) ◇ (X2 ◇ (X0 ◇ ((X1 ◇ X1) ◇ X2))))) ◇ sK1))) := superpose eq5831 eq6853 -- forward demodulation 6853,5831
  have eq7108 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ ((X0 ◇ ((X0 ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2)) ◇ sK1))) := superpose eq4874 eq6938 -- forward demodulation 6938,4874
  have eq7252 (X0 X3 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq1181 eq7108 -- forward demodulation 7108,1181
  subsumption eq7252 eq1495

theorem Equation42323216_implies_Equation73210913 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73210913 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation73231927_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation73231927 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq9 (X0 X1 X2 X3 X4 : G) : (((X4 ◇ X4) ◇ X0) ◇ ((X3 ◇ X4) ◇ (X3 ◇ X4))) = ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) := superpose eq6 eq6 -- superposition 6,6
  have eq31 (X0 X1 X2 X3 : G) : (((X2 ◇ X2) ◇ (X0 ◇ X3)) ◇ (((X0 ◇ X1) ◇ X2) ◇ ((X0 ◇ X1) ◇ X2))) = (((X3 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X1)) := superpose eq6 eq9 -- superposition 9,6
  have eq36 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ ((X0 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X3) ◇ (X0 ◇ X3))))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq43 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) = X2 := superpose eq9 eq6 -- superposition 6,9
  have eq63 (X0 X1 X2 : G) : (X0 ◇ X2) = (((X0 ◇ X1) ◇ (X0 ◇ X1)) ◇ (((X2 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X0 ◇ X1))) := superpose eq6 eq36 -- superposition 36,6
  have eq83 (X0 X1 : G) : ((X1 ◇ X0) ◇ (X1 ◇ X0)) = ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq6 eq43 -- superposition 43,6
  have eq154 (X0 : G) : (X0 ◇ X0) = (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq83 eq6 -- superposition 6,83
  have eq185 (X0 X1 : G) : (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1)) ◇ (X0 ◇ X0)) = X1 := superpose eq154 eq43 -- superposition 43,154
  have eq186 (X0 X1 X2 X3 : G) : ((X2 ◇ X3) ◇ (X1 ◇ ((X3 ◇ (X0 ◇ X0)) ◇ (X2 ◇ (X0 ◇ X0))))) = (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0)) := superpose eq154 eq9 -- superposition 9,154
  have eq187 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X0 ◇ X0)))) = X1 := superpose eq154 eq36 -- superposition 36,154
  have eq206 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X2)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1))) = X2 := superpose eq154 eq43 -- superposition 43,154
  have eq211 (X0 X2 : G) : (((X2 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) = X2 := superpose eq31 eq206 -- forward demodulation 206,31
  have eq230 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X0) = ((X1 ◇ X2) ◇ (X0 ◇ ((X2 ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X0 ◇ X0))))) := superpose eq211 eq6 -- superposition 6,211
  have eq252 (X0 : G) : ((X0 ◇ X0) ◇ X0) = (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0)) := superpose eq186 eq230 -- forward demodulation 230,186
  have eq322 (X0 X1 X2 : G) : (((X2 ◇ X2) ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) = (((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ X1)) := superpose eq6 eq185 -- superposition 185,6
  have eq365 (X0 X1 : G) : ((X1 ◇ X0) ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (X0 ◇ X1)) := superpose eq63 eq187 -- superposition 187,63
  have eq424 (X0 X1 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X0)) = X1 := superpose eq365 eq211 -- superposition 211,365
  have eq429 (X0 : G) : ((X0 ◇ X0) ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq365 eq252 -- superposition 252,365
  have eq454 (X0 : G) : ((X0 ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq365 eq211 -- superposition 211,365
  have eq511 (X0 X1 X2 : G) : (X0 ◇ ((X2 ◇ (X1 ◇ X2)) ◇ (X1 ◇ (X1 ◇ X2)))) = (X0 ◇ (((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X1 ◇ X2))) := superpose eq36 eq424 -- superposition 424,36
  have eq597 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0))) := superpose eq429 eq424 -- superposition 424,429
  have eq598 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq424 eq597 -- forward demodulation 597,424
  have eq634 (X0 X1 : G) : (X0 ◇ X1) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X1))) := superpose eq598 eq36 -- superposition 36,598
  have eq635 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X1)) = (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2))) := superpose eq598 eq9 -- superposition 9,598
  have eq672 (X0 : G) : (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X0 := superpose eq598 eq454 -- superposition 454,598
  have eq681 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq454 eq36 -- superposition 36,454
  have eq698 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ X0) ◇ (((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ (X0 ◇ (X0 ◇ X0)))) := superpose eq454 eq424 -- superposition 424,454
  have eq699 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = ((((X0 ◇ (X0 ◇ X0)) ◇ (X0 ◇ (X0 ◇ X0))) ◇ X0) ◇ (((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0))) ◇ (X0 ◇ (X0 ◇ (X0 ◇ X0))))) := superpose eq511 eq698 -- forward demodulation 698,511
  have eq716 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) = X0 := superpose eq598 eq681 -- forward demodulation 681,598
  have eq722 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X0 ◇ X0))) := superpose eq598 eq699 -- forward demodulation 699,598
  have eq737 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X0 ◇ X0)))) := superpose eq365 eq722 -- forward demodulation 722,365
  have eq740 (X0 : G) : ((X0 ◇ X0) ◇ (X0 ◇ X0)) = (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq429 eq737 -- forward demodulation 737,429
  have eq742 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X0 ◇ X0)) := superpose eq154 eq740 -- forward demodulation 740,154
  have eq745 (X0 X1 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X0))) = X1 := superpose eq716 eq36 -- superposition 36,716
  have eq1281 (X0 X1 X2 : G) : ((X0 ◇ (X2 ◇ X2)) ◇ X0) = (((X1 ◇ X1) ◇ (X2 ◇ X2)) ◇ ((X2 ◇ X1) ◇ (X2 ◇ X1))) := superpose eq745 eq9 -- superposition 9,745
  have eq1305 (X0 X2 : G) : ((X2 ◇ X2) ◇ (X2 ◇ X2)) = ((X0 ◇ (X2 ◇ X2)) ◇ X0) := superpose eq635 eq1281 -- forward demodulation 1281,635
  have eq1326 (X0 X2 : G) : (X2 ◇ X2) = ((X0 ◇ (X2 ◇ X2)) ◇ X0) := superpose eq742 eq1305 -- forward demodulation 1305,742
  have eq1380 (X0 X1 : G) : (X1 ◇ X1) = ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0))) := superpose eq1326 eq1326 -- superposition 1326,1326
  have eq1421 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (((X1 ◇ (X0 ◇ X0)) ◇ (X1 ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0))) := superpose eq1326 eq634 -- superposition 634,1326
  have eq1423 (X0 X1 X2 X3 : G) : (((X3 ◇ X1) ◇ (X2 ◇ X1)) ◇ (X0 ◇ X0)) = ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X0))) := superpose eq1326 eq36 -- superposition 36,1326
  have eq1427 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0)))) := superpose eq1423 eq1421 -- forward demodulation 1421,1423
  have eq1452 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X0 ◇ X0)))) := superpose eq742 eq1427 -- forward demodulation 1427,742
  have eq1463 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq1380 eq1452 -- forward demodulation 1452,1380
  have eq1514 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X1)) = ((X1 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq1463 eq365 -- superposition 365,1463
  have eq1528 (X0 X1 X2 X3 : G) : ((X3 ◇ X1) ◇ (X2 ◇ X1)) = ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) := superpose eq1463 eq36 -- superposition 36,1463
  have eq1575 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq1463 eq672 -- superposition 672,1463
  have eq1576 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq1463 eq742 -- superposition 742,1463
  have eq1597 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ ((X3 ◇ X3) ◇ X1))) = (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ ((X4 ◇ (X3 ◇ X3)) ◇ (X0 ◇ X0)))) := superpose eq1463 eq9 -- superposition 9,1463
  have eq1627 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq1463 eq598 -- superposition 598,1463
  have eq1658 (X0 X2 X3 X4 : G) : (((X3 ◇ X3) ◇ X2) ◇ (X3 ◇ X3)) = (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ ((X4 ◇ (X3 ◇ X3)) ◇ (X0 ◇ X0)))) := superpose eq322 eq1597 -- forward demodulation 1597,322
  have eq1697 (X1 X2 X3 : G) : ((X3 ◇ X1) ◇ (X2 ◇ X1)) = ((X1 ◇ X1) ◇ (X2 ◇ X3)) := superpose eq1575 eq1528 -- forward demodulation 1528,1575
  have eq1705 (X0 X1 X2 : G) : (X1 ◇ X2) = (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X1)) := superpose eq1575 eq1514 -- forward demodulation 1514,1575
  have eq1745 (X2 X3 X4 : G) : (((X3 ◇ X3) ◇ X2) ◇ (X3 ◇ X3)) = (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ (X4 ◇ (X3 ◇ X3)))) := superpose eq1575 eq1658 -- forward demodulation 1658,1575
  have eq1762 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X1)) := superpose eq1627 eq1705 -- forward demodulation 1705,1627
  have eq1783 (X2 X3 X4 : G) : (((X3 ◇ X3) ◇ X2) ◇ (X3 ◇ X3)) = (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ X4)) := superpose eq1575 eq1745 -- forward demodulation 1745,1575
  have eq1794 (X2 X3 X4 : G) : ((X3 ◇ X3) ◇ X2) = (((X3 ◇ X3) ◇ X4) ◇ (X2 ◇ X4)) := superpose eq1575 eq1783 -- forward demodulation 1783,1575
  have eq1821 (X0 X1 X2 X3 : G) : (X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ X2)))) = X3 := superpose eq1575 eq6 -- superposition 6,1575
  have eq1945 (X0 X1 X2 X3 : G) : (X0 ◇ (((X2 ◇ X2) ◇ X3) ◇ ((X1 ◇ X1) ◇ X0))) = X3 := superpose eq1794 eq1821 -- forward demodulation 1821,1794
  have eq2147 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1576 eq7 -- superposition 7,1576
  have eq2148 (X0 : G) : sK0 ≠ (sK1 ◇ ((sK2 ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK0)))) := superpose eq1697 eq2147 -- forward demodulation 2147,1697
  have eq2218 (X0 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X0) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq1762 eq2148 -- forward demodulation 2148,1762
  subsumption eq2218 eq1945

theorem Equation42323216_implies_Equation73231927 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73231927 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation73173204_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation73173204
#print axioms HNAllLaws.Equation42323216_implies_Equation73179688
#print axioms HNAllLaws.Equation42323216_implies_Equation73180065
#print axioms HNAllLaws.Equation42323216_implies_Equation73180415
#print axioms HNAllLaws.Equation42323216_implies_Equation73180442
#print axioms HNAllLaws.Equation73180499_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation73180499
#print axioms HNAllLaws.Equation73186121_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation73186121
#print axioms HNAllLaws.Equation73198517_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation73198517
#print axioms HNAllLaws.Equation73210913_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation73210913
#print axioms HNAllLaws.Equation73231927_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation73231927
