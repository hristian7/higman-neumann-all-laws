import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward
import Mathlib.Data.Fintype.Card

namespace HNAllLaws

theorem Equation129416953_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation129416953 G) : Equation42323216 G := by
  have onto0 (y z : G) : Function.Surjective (fun v => (v ◇ (y ◇ z))) := by
    intro t
    have inj : Function.Injective (fun x : G => ((((y ◇ y) ◇ (((x ◇ x) ◇ y) ◇ x)) ◇ z) ◇ (y ◇ z))) := by
      intro a b hab
      exact (h a y z).trans
        ((congrArg (fun hole : G => hole) hab).trans (h b y z).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(((y ◇ y) ◇ (((a ◇ a) ◇ y) ◇ a)) ◇ z), ha⟩
  let finv0 (y z t : G) : G := Classical.choose (onto0 y z t)
  have h0r (y z a : G) : ((finv0 y z a) ◇ (y ◇ z)) = a := Classical.choose_spec (onto0 y z a)
  have h0l (y z a : G) : finv0 y z (a ◇ (y ◇ z)) = a :=
    Finite.injective_iff_surjective.mpr (onto0 y z) (h0r y z (a ◇ (y ◇ z)))
  have onto1 (z : G) : Function.Surjective (fun v => (v ◇ z)) := by
    intro t
    have inj : Function.Injective (fun x : G => (((t ◇ t) ◇ (((x ◇ x) ◇ t) ◇ x)) ◇ z)) := by
      intro a b hab
      exact (h a t z).trans
        ((congrArg (fun hole : G => (hole ◇ (t ◇ z))) hab).trans (h b t z).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨((t ◇ t) ◇ (((a ◇ a) ◇ t) ◇ a)), ha⟩
  let finv1 (z t : G) : G := Classical.choose (onto1 z t)
  have h1r (z a : G) : ((finv1 z a) ◇ z) = a := Classical.choose_spec (onto1 z a)
  have h1l (z a : G) : finv1 z (a ◇ z) = a :=
    Finite.injective_iff_surjective.mpr (onto1 z) (h1r z (a ◇ z))
  have onto2 (y : G) : Function.Surjective (fun v => ((y ◇ y) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => ((y ◇ y) ◇ (((x ◇ x) ◇ y) ◇ x))) := by
      intro a b hab
      exact (h a y t).trans
        ((congrArg (fun hole : G => ((hole ◇ t) ◇ (y ◇ t))) hab).trans (h b y t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(((a ◇ a) ◇ y) ◇ a), ha⟩
  let finv2 (y t : G) : G := Classical.choose (onto2 y t)
  have h2r (y a : G) : ((y ◇ y) ◇ (finv2 y a)) = a := Classical.choose_spec (onto2 y a)
  have h2l (y a : G) : finv2 y ((y ◇ y) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto2 y) (h2r y ((y ◇ y) ◇ a))
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq12 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0)) ◇ X2) ◇ (X1 ◇ X2)) = X0 := mod_symm (h ..)
  have eq13 (X0 X1 X2 : G) : ((finv0 X0 X1 X2) ◇ (X0 ◇ X1)) = X2 := mod_symm (h0r ..)
  have eq14 (X0 X1 X2 : G) : (finv0 X0 X1 (X2 ◇ (X0 ◇ X1))) = X2 := mod_symm (h0l ..)
  have eq15 (X0 X1 : G) : ((finv1 X0 X1) ◇ X0) = X1 := mod_symm (h1r ..)
  have eq16 (X0 X1 : G) : (finv1 X0 (X1 ◇ X0)) = X1 := mod_symm (h1l ..)
  have eq17 (X0 X1 : G) : ((X0 ◇ X0) ◇ (finv2 X0 X1)) = X1 := mod_symm (h2r ..)
  have eq18 (X0 X1 : G) : (finv2 X0 ((X0 ◇ X0) ◇ X1)) = X1 := mod_symm (h2l ..)
  have eq19 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq20 (X0 X1 : G) : (X1 ◇ X1) = (finv1 (finv2 X1 X0) X0) := superpose eq17 eq16 -- superposition 16,17
  have eq21 (X0 X1 X2 : G) : ((finv0 (finv1 X1 X0) X1 X2) ◇ X0) = X2 := superpose eq15 eq13 -- superposition 13,15
  have eq24 (X0 X1 X2 : G) : (finv0 X1 X2 X0) = (finv1 (X1 ◇ X2) X0) := superpose eq13 eq16 -- superposition 16,13
  have eq27 (X0 X1 X2 : G) : ((finv0 X0 X0 X2) ◇ (finv1 (finv2 X0 X1) X1)) = X2 := superpose eq20 eq13 -- superposition 13,20
  have eq28 (X0 X1 : G) : (finv1 X0 (finv1 (finv2 X0 X1) X1)) = X0 := superpose eq20 eq16 -- superposition 16,20
  have eq29 (X0 X1 X2 : G) : (finv2 X0 ((finv1 (finv2 X0 X1) X1) ◇ X2)) = X2 := superpose eq20 eq18 -- superposition 18,20
  have eq30 (X0 X1 X2 : G) : ((finv1 (finv2 X0 X1) X1) ◇ (finv2 X0 X2)) = X2 := superpose eq20 eq17 -- superposition 17,20
  have eq31 (X0 X1 : G) : (X0 ◇ X0) = (finv2 X0 (finv1 (finv2 (X0 ◇ X0) X1) X1)) := superpose eq20 eq18 -- superposition 18,20
  have eq36 (X0 X1 X2 : G) : (finv0 (finv1 X1 X0) X1 (X2 ◇ X0)) = X2 := superpose eq15 eq14 -- superposition 14,15
  have eq37 (X0 X1 X2 : G) : (X0 ◇ X1) = (finv0 X0 X1 (finv1 (finv2 (X0 ◇ X1) X2) X2)) := superpose eq20 eq14 -- superposition 14,20
  have eq55 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X1) ◇ X0)) ◇ X2) = (finv0 X1 X2 X0) := superpose eq12 eq14 -- superposition 14,12
  have eq71 (X0 X1 X2 : G) : (finv1 X1 X0) = (finv0 (finv1 X2 X1) X2 X0) := superpose eq21 eq16 -- superposition 16,21
  have eq78 (X0 X1 X2 : G) : (finv0 (X1 ◇ X1) (finv2 X1 X0) X2) = (finv1 X0 X2) := superpose eq17 eq24 -- superposition 24,17
  have eq225 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((finv1 (finv2 X1 X2) X2) ◇ X0) := superpose eq29 eq17 -- superposition 17,29
  have eq324 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X2 ◇ X2) ◇ X0) ◇ X2)) = (finv1 X1 (finv0 X0 X1 X2)) := superpose eq55 eq16 -- superposition 16,55
  have eq349 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ X1)) = (X0 ◇ (finv1 (finv2 X1 X2) X2)) := superpose eq14 eq27 -- superposition 27,14
  have eq2319 (X0 X1 X2 X3 : G) : (finv1 X0 (finv0 X1 X0 X2)) = (finv1 X3 (finv0 X1 X3 X2)) := superpose eq324 eq324 -- superposition 324,324
  have eq2329 (X0 X1 X2 X3 : G) : (finv0 X1 X3 X2) = ((finv1 X0 (finv0 X1 X0 X2)) ◇ X3) := superpose eq324 eq55 -- superposition 55,324
  have eq2427 (X0 X1 X2 X3 : G) : (finv1 X3 X0) = (finv1 X1 (finv0 X2 X1 (X0 ◇ (X2 ◇ X3)))) := superpose eq14 eq2319 -- superposition 2319,14
  have eq2607 (X0 X1 X2 X3 : G) : (finv0 (finv1 X2 X0) X3 X1) = ((finv1 X2 (finv1 X0 X1)) ◇ X3) := superpose eq71 eq2329 -- superposition 2329,71
  have eq2612 (X0 X1 X2 X3 : G) : (finv0 X1 X2 (X0 ◇ (X1 ◇ X3))) = ((finv1 X3 X0) ◇ X2) := superpose eq14 eq2329 -- superposition 2329,14
  have eq2613 (X0 X1 X2 X3 : G) : (finv0 (finv1 X1 X2) X3 (X0 ◇ X2)) = ((finv1 X1 X0) ◇ X3) := superpose eq36 eq2329 -- superposition 2329,36
  have eq2620 (X0 X1 X2 X3 : G) : (finv0 X0 X2 (finv1 (finv2 (X0 ◇ X1) X3) X3)) = ((finv1 X1 (X0 ◇ X1)) ◇ X2) := superpose eq37 eq2329 -- superposition 2329,37
  have eq2718 (X0 X1 X2 X3 : G) : (X0 ◇ X2) = (finv0 X0 X2 (finv1 (finv2 (X0 ◇ X1) X3) X3)) := superpose eq16 eq2620 -- forward demodulation 2620,16
  have eq3140 (X0 X1 X2 X3 X4 : G) : (finv1 X2 (finv1 (finv2 X0 X3) X3)) = (finv1 X4 (finv0 X1 X4 ((X0 ◇ X0) ◇ (X1 ◇ X2)))) := superpose eq225 eq2427 -- superposition 2427,225
  have eq3182 (X0 X2 X3 : G) : (finv1 X2 (finv1 (finv2 X0 X3) X3)) = (finv1 X2 (X0 ◇ X0)) := superpose eq2427 eq3140 -- forward demodulation 3140,2427
  have eq4528 (X0 X1 X2 : G) : (X0 ◇ X2) = (finv0 (finv1 X0 (finv2 X0 X1)) X2 X1) := superpose eq28 eq2607 -- superposition 2607,28
  have eq4893 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ ((finv1 X0 (finv2 X0 X2)) ◇ X1)) = X2 := superpose eq4528 eq13 -- superposition 13,4528
  have eq5127 (X0 X1 X2 X3 : G) : (X0 ◇ ((finv1 (finv1 (finv2 X1 X2) X2) (finv2 (finv1 (finv2 X1 X2) X2) X3)) ◇ (finv2 X1 X0))) = X3 := superpose eq30 eq4893 -- superposition 4893,30
  have eq5564 (X0 X1 X2 X3 : G) : ((finv1 X0 X1) ◇ (finv2 X2 X3)) = (finv1 X3 (X1 ◇ ((X2 ◇ X2) ◇ X0))) := superpose eq2612 eq78 -- superposition 78,2612
  have eq5572 (X0 X1 X2 X3 : G) : (X1 ◇ ((finv1 X2 X3) ◇ X0)) = (((finv1 X0 X1) ◇ X2) ◇ X3) := superpose eq2612 eq21 -- superposition 21,2612
  have eq6524 (X0 X1 X2 X3 : G) : ((finv1 X0 X1) ◇ X0) = (finv1 X1 (finv1 (finv2 ((finv1 X0 X1) ◇ X2) X3) X3)) := superpose eq2718 eq71 -- superposition 71,2718
  have eq6535 (X0 X1 X2 X3 : G) : (finv1 X1 (finv1 (finv2 ((finv1 X0 X1) ◇ X2) X3) X3)) = X1 := superpose eq15 eq6524 -- forward demodulation 6524,15
  have eq6823 (X0 X1 X3 : G) : (finv1 X1 (finv1 (finv2 X0 X3) X3)) = X1 := superpose eq30 eq6535 -- superposition 6535,30
  have eq7197 (X0 X1 : G) : (finv1 X0 (X1 ◇ X1)) = X0 := superpose eq6823 eq3182 -- superposition 3182,6823
  have eq7207 (X0 X1 X2 X3 X4 : G) : ((finv1 X0 X4) ◇ X3) = (finv0 X0 X3 (X4 ◇ (finv1 (finv2 X1 X2) X2))) := superpose eq6823 eq2613 -- superposition 2613,6823
  have eq7243 (X0 X1 X2 X3 : G) : (X0 ◇ X1) = (finv0 X0 X1 (finv2 (X0 ◇ X1) (finv1 (finv2 X2 X3) X3))) := superpose eq6823 eq37 -- superposition 37,6823
  have eq7397 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq7197 eq15 -- superposition 15,7197
  have eq8125 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq7397 eq19 -- superposition 19,7397
  have eq8456 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((finv1 (finv2 X0 X1) X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq225 eq8125 -- superposition 8125,225
  have eq8478 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X1 ◇ ((finv1 sK0 sK2) ◇ (finv2 X0 X1))) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq5572 eq8456 -- forward demodulation 8456,5572
  have eq8875 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((finv1 (finv2 (X0 ◇ X0) X1) X1) ◇ ((finv1 sK0 sK2) ◇ (X0 ◇ X0))) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq31 eq8478 -- superposition 8478,31
  have eq8919 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X1 ◇ ((finv1 ((finv1 sK0 sK2) ◇ (X0 ◇ X0)) (((X0 ◇ X0) ◇ sK1) ◇ sK2)) ◇ (finv2 (X0 ◇ X0) X1)))) := superpose eq5572 eq8875 -- forward demodulation 8875,5572
  have eq8930 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X1 ◇ ((finv0 (finv1 sK0 sK2) (X0 ◇ X0) (((X0 ◇ X0) ◇ sK1) ◇ sK2)) ◇ (finv2 (X0 ◇ X0) X1)))) := superpose eq24 eq8919 -- forward demodulation 8919,24
  have eq8935 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X1 ◇ (((finv1 sK0 ((X0 ◇ X0) ◇ sK1)) ◇ (X0 ◇ X0)) ◇ (finv2 (X0 ◇ X0) X1)))) := superpose eq2613 eq8930 -- forward demodulation 8930,2613
  have eq8939 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X1 ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((finv1 (X0 ◇ X0) (finv2 (X0 ◇ X0) X1)) ◇ sK0)))) := superpose eq5572 eq8935 -- forward demodulation 8935,5572
  have eq8940 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (X1 ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((finv0 X0 X0 (finv2 (X0 ◇ X0) X1)) ◇ sK0)))) := superpose eq24 eq8939 -- forward demodulation 8939,24
  have eq9558 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ ((finv0 X1 X1 (finv2 (X1 ◇ X1) (finv1 (finv2 X0 X2) X2))) ◇ sK0)))) := superpose eq225 eq8940 -- superposition 8940,225
  have eq9561 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ sK1) ◇ ((X1 ◇ X1) ◇ sK0)))) := superpose eq7243 eq9558 -- forward demodulation 9558,7243
  have eq9808 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((finv1 (finv2 X0 X1) X1) ◇ sK0)))) := superpose eq225 eq9561 -- superposition 9561,225
  have eq10408 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((finv1 (finv2 X2 X3) X3) ◇ sK0)))) := superpose eq7397 eq9808 -- superposition 9808,7397
  have eq11296 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv1 X0 (finv0 sK1 X0 ((finv1 (finv2 X1 X2) X2) ◇ sK0)))) := superpose eq324 eq10408 -- superposition 10408,324
  have eq11516 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv1 X1 (finv0 sK1 X1 ((X0 ◇ X0) ◇ sK0)))) := superpose eq225 eq11296 -- superposition 11296,225
  have eq11658 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv1 X2 (finv0 sK1 X2 (((finv1 (finv2 X0 X1) X1) ◇ (X0 ◇ X0)) ◇ sK0)))) := superpose eq225 eq11516 -- superposition 11516,225
  have eq11685 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv1 X2 (finv0 sK1 X2 (X1 ◇ ((finv1 (X0 ◇ X0) sK0) ◇ (finv2 X0 X1)))))) := superpose eq5572 eq11658 -- forward demodulation 11658,5572
  have eq11687 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv1 X2 (finv0 sK1 X2 (X1 ◇ ((finv0 X0 X0 sK0) ◇ (finv2 X0 X1)))))) := superpose eq24 eq11685 -- forward demodulation 11685,24
  have eq14423 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv1 X1 (finv0 sK1 X1 (((X2 ◇ X2) ◇ X0) ◇ ((finv0 X2 X2 sK0) ◇ X0))))) := superpose eq18 eq11687 -- superposition 11687,18
  have eq20142 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv1 X2 (finv0 sK1 X2 (((X0 ◇ X0) ◇ (finv0 X0 X0 sK0)) ◇ (finv1 (finv2 (finv0 X0 X0 sK0) X1) X1))))) := superpose eq349 eq14423 -- superposition 14423,349
  have eq20147 (X0 X2 : G) : sK0 ≠ (sK1 ◇ (finv1 X2 ((finv1 sK1 ((X0 ◇ X0) ◇ (finv0 X0 X0 sK0))) ◇ X2))) := superpose eq7207 eq20142 -- forward demodulation 20142,7207
  have eq20159 (X0 : G) : sK0 ≠ (sK1 ◇ (finv1 sK1 ((X0 ◇ X0) ◇ (finv0 X0 X0 sK0)))) := superpose eq16 eq20147 -- forward demodulation 20147,16
  have eq20171 (X0 : G) : sK0 ≠ (sK1 ◇ (finv1 sK1 (((finv1 X0 (finv2 X0 sK0)) ◇ (finv1 X0 (finv2 X0 sK0))) ◇ (X0 ◇ (finv1 X0 (finv2 X0 sK0)))))) := superpose eq4528 eq20159 -- superposition 20159,4528
  have eq20177 (X0 : G) : sK0 ≠ (sK1 ◇ (finv1 sK1 ((finv2 X0 sK0) ◇ ((finv1 (finv1 X0 (finv2 X0 sK0)) (X0 ◇ (finv1 X0 (finv2 X0 sK0)))) ◇ X0)))) := superpose eq5572 eq20171 -- forward demodulation 20171,5572
  have eq20179 (X0 : G) : sK0 ≠ (sK1 ◇ (finv1 sK1 ((finv2 X0 sK0) ◇ (X0 ◇ X0)))) := superpose eq16 eq20177 -- forward demodulation 20177,16
  have eq20218 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv1 sK1 ((finv2 (finv1 (finv2 X0 X1) X1) sK0) ◇ ((X0 ◇ X0) ◇ (finv1 (finv2 X0 X1) X1))))) := superpose eq225 eq20179 -- superposition 20179,225
  have eq20222 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((finv1 (finv1 (finv2 X0 X1) X1) (finv2 (finv1 (finv2 X0 X1) X1) sK0)) ◇ (finv2 X0 sK1))) := superpose eq5564 eq20218 -- forward demodulation 20218,5564
  subsumption eq20222 eq5127

theorem Equation42323216_implies_Equation129416953 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation129416953 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation129420890_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation129420890 G) : Equation42323216 G := by
  have onto0 (y z : G) : Function.Surjective (fun v => (v ◇ (y ◇ z))) := by
    intro t
    have inj : Function.Injective (fun x : G => ((((y ◇ y) ◇ (((y ◇ y) ◇ y) ◇ x)) ◇ z) ◇ (y ◇ z))) := by
      intro a b hab
      exact (h a y z).trans
        ((congrArg (fun hole : G => hole) hab).trans (h b y z).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(((y ◇ y) ◇ (((y ◇ y) ◇ y) ◇ a)) ◇ z), ha⟩
  let finv0 (y z t : G) : G := Classical.choose (onto0 y z t)
  have h0r (y z a : G) : ((finv0 y z a) ◇ (y ◇ z)) = a := Classical.choose_spec (onto0 y z a)
  have h0l (y z a : G) : finv0 y z (a ◇ (y ◇ z)) = a :=
    Finite.injective_iff_surjective.mpr (onto0 y z) (h0r y z (a ◇ (y ◇ z)))
  have onto1 (z : G) : Function.Surjective (fun v => (v ◇ z)) := by
    intro t
    have inj : Function.Injective (fun x : G => (((t ◇ t) ◇ (((t ◇ t) ◇ t) ◇ x)) ◇ z)) := by
      intro a b hab
      exact (h a t z).trans
        ((congrArg (fun hole : G => (hole ◇ (t ◇ z))) hab).trans (h b t z).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨((t ◇ t) ◇ (((t ◇ t) ◇ t) ◇ a)), ha⟩
  let finv1 (z t : G) : G := Classical.choose (onto1 z t)
  have h1r (z a : G) : ((finv1 z a) ◇ z) = a := Classical.choose_spec (onto1 z a)
  have h1l (z a : G) : finv1 z (a ◇ z) = a :=
    Finite.injective_iff_surjective.mpr (onto1 z) (h1r z (a ◇ z))
  have onto2 (y : G) : Function.Surjective (fun v => ((y ◇ y) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => ((y ◇ y) ◇ (((y ◇ y) ◇ y) ◇ x))) := by
      intro a b hab
      exact (h a y t).trans
        ((congrArg (fun hole : G => ((hole ◇ t) ◇ (y ◇ t))) hab).trans (h b y t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(((y ◇ y) ◇ y) ◇ a), ha⟩
  let finv2 (y t : G) : G := Classical.choose (onto2 y t)
  have h2r (y a : G) : ((y ◇ y) ◇ (finv2 y a)) = a := Classical.choose_spec (onto2 y a)
  have h2l (y a : G) : finv2 y ((y ◇ y) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto2 y) (h2r y ((y ◇ y) ◇ a))
  have onto3 (y : G) : Function.Surjective (fun v => (((y ◇ y) ◇ y) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => (((y ◇ y) ◇ y) ◇ x)) := by
      intro a b hab
      exact (h a y t).trans
        ((congrArg (fun hole : G => ((((y ◇ y) ◇ hole) ◇ t) ◇ (y ◇ t))) hab).trans (h b y t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨a, ha⟩
  let finv3 (y t : G) : G := Classical.choose (onto3 y t)
  have h3r (y a : G) : (((y ◇ y) ◇ y) ◇ (finv3 y a)) = a := Classical.choose_spec (onto3 y a)
  have h3l (y a : G) : finv3 y (((y ◇ y) ◇ y) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto3 y) (h3r y (((y ◇ y) ◇ y) ◇ a))
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq14 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ X0)) ◇ X2) ◇ (X1 ◇ X2)) = X0 := mod_symm (h ..)
  have eq15 (X0 X1 X2 : G) : ((finv0 X0 X1 X2) ◇ (X0 ◇ X1)) = X2 := mod_symm (h0r ..)
  have eq16 (X0 X1 X2 : G) : (finv0 X0 X1 (X2 ◇ (X0 ◇ X1))) = X2 := mod_symm (h0l ..)
  have eq17 (X0 X1 : G) : ((finv1 X0 X1) ◇ X0) = X1 := mod_symm (h1r ..)
  have eq18 (X0 X1 : G) : (finv1 X0 (X1 ◇ X0)) = X1 := mod_symm (h1l ..)
  have eq19 (X0 X1 : G) : ((X0 ◇ X0) ◇ (finv2 X0 X1)) = X1 := mod_symm (h2r ..)
  have eq20 (X0 X1 : G) : (finv2 X0 ((X0 ◇ X0) ◇ X1)) = X1 := mod_symm (h2l ..)
  have eq21 (X0 X1 : G) : (((X0 ◇ X0) ◇ X0) ◇ (finv3 X0 X1)) = X1 := mod_symm (h3r ..)
  have eq22 (X0 X1 : G) : (finv3 X0 (((X0 ◇ X0) ◇ X0) ◇ X1)) = X1 := mod_symm (h3l ..)
  have eq23 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq24 (X0 X1 : G) : (X1 ◇ X1) = (finv1 (finv2 X1 X0) X0) := superpose eq19 eq18 -- superposition 18,19
  have eq25 (X0 X1 X2 : G) : ((finv0 (finv1 X1 X0) X1 X2) ◇ X0) = X2 := superpose eq17 eq15 -- superposition 15,17
  have eq28 (X0 X1 X2 : G) : (finv0 X1 X2 X0) = (finv1 (X1 ◇ X2) X0) := superpose eq15 eq18 -- superposition 18,15
  have eq31 (X0 X1 X2 : G) : ((finv0 X0 X0 X2) ◇ (finv1 (finv2 X0 X1) X1)) = X2 := superpose eq24 eq15 -- superposition 15,24
  have eq33 (X0 X1 X2 : G) : (finv2 X0 ((finv1 (finv2 X0 X1) X1) ◇ X2)) = X2 := superpose eq24 eq20 -- superposition 20,24
  have eq39 (X0 X1 X2 X3 : G) : (finv0 (finv0 X1 X2 X0) (X1 ◇ X2) (X3 ◇ X0)) = X3 := superpose eq15 eq16 -- superposition 16,15
  have eq47 (X0 X1 X2 : G) : (((finv1 (finv2 X0 X1) X1) ◇ X0) ◇ (finv3 X0 X2)) = X2 := superpose eq24 eq21 -- superposition 21,24
  have eq50 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = (finv1 (finv3 X1 X0) X0) := superpose eq21 eq18 -- superposition 18,21
  have eq57 (X0 X1 X2 : G) : (finv1 X1 X0) = (finv0 (finv1 X2 X1) X2 X0) := superpose eq25 eq18 -- superposition 18,25
  have eq62 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = (finv3 X0 (finv1 (finv2 ((X0 ◇ X0) ◇ X0) X1) X1)) := superpose eq24 eq22 -- superposition 22,24
  have eq66 (X0 X1 X2 X3 : G) : (finv0 (finv0 X1 X2 X0) (X1 ◇ X2) X3) = (finv1 X0 X3) := superpose eq15 eq28 -- superposition 28,15
  have eq77 (X0 X1 X2 : G) : (finv3 X1 X0) = ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (X1 ◇ X2)) := superpose eq21 eq14 -- superposition 14,21
  have eq87 (X0 X1 : G) : (X1 ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ X0))) = (finv2 ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ X0)) X0) := superpose eq14 eq20 -- superposition 20,14
  have eq124 (X0 X1 X2 : G) : ((finv1 (finv3 X0 X1) X1) ◇ (finv3 X0 X2)) = X2 := superpose eq50 eq21 -- superposition 21,50
  have eq128 (X0 X1 X2 : G) : (finv0 (X0 ◇ X0) X0 X2) = (finv1 (finv1 (finv3 X0 X1) X1) X2) := superpose eq50 eq28 -- superposition 28,50
  have eq131 (X0 X1 : G) : (X0 ◇ X0) = (finv1 X0 (finv1 (finv3 X0 X1) X1)) := superpose eq50 eq18 -- superposition 18,50
  have eq276 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((finv1 (finv2 X1 X2) X2) ◇ X0) := superpose eq33 eq19 -- superposition 19,33
  have eq298 (X0 X1 X2 X3 : G) : (finv0 (finv0 (X0 ◇ X0) X0 X2) (finv1 (finv3 X0 X1) X1) (X3 ◇ X2)) = X3 := superpose eq50 eq39 -- superposition 39,50
  have eq472 (X0 X1 X2 X3 : G) : (finv3 X0 X2) = ((((finv1 (finv2 X0 X1) X1) ◇ X2) ◇ X3) ◇ (X0 ◇ X3)) := superpose eq24 eq77 -- superposition 77,24
  have eq473 (X0 X1 X2 : G) : (finv3 X1 (finv2 X1 X0)) = ((X0 ◇ X2) ◇ (X1 ◇ X2)) := superpose eq19 eq77 -- superposition 77,19
  have eq477 (X0 X1 X2 : G) : (finv3 X0 (X0 ◇ X0)) = (((finv1 (finv2 (X0 ◇ X0) X1) X1) ◇ X2) ◇ (X0 ◇ X2)) := superpose eq24 eq77 -- superposition 77,24
  have eq478 (X0 X1 : G) : (finv3 X1 (X1 ◇ X1)) = (X0 ◇ (X1 ◇ (finv2 (X1 ◇ X1) X0))) := superpose eq19 eq77 -- superposition 77,19
  have eq481 (X0 X1 : G) : (finv3 (X0 ◇ X0) X1) = ((finv3 X0 (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X1))) := superpose eq77 eq77 -- superposition 77,77
  have eq482 (X0 X1 X2 : G) : (finv3 X0 X1) = ((finv1 (finv2 ((X0 ◇ X0) ◇ X1) X2) X2) ◇ (X0 ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq24 eq77 -- superposition 77,24
  have eq501 (X0 X1 : G) : (X0 ◇ ((X0 ◇ X0) ◇ X1)) = (finv2 ((X0 ◇ X0) ◇ X1) (finv3 X0 X1)) := superpose eq77 eq20 -- superposition 20,77
  have eq502 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X1) ◇ X2) = (finv0 X0 X2 (finv3 X0 X1)) := superpose eq77 eq16 -- superposition 16,77
  have eq1003 (X0 X1 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X1)) = (finv3 X0 (finv2 ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X1)) X1)) := superpose eq87 eq22 -- superposition 22,87
  have eq1038 (X0 X1 : G) : ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (finv0 ((X0 ◇ X0) ◇ X0) X1 (finv3 ((X0 ◇ X0) ◇ X0) ((X0 ◇ X0) ◇ X0)))) = (finv3 X0 (finv2 ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (finv0 ((X0 ◇ X0) ◇ X0) X1 (finv3 ((X0 ◇ X0) ◇ X0) ((X0 ◇ X0) ◇ X0)))) X1)) := superpose eq502 eq1003 -- forward demodulation 1003,502
  have eq1076 (X0 X1 : G) : ((finv0 X0 ((X0 ◇ X0) ◇ X0) (finv3 X0 X0)) ◇ (finv0 ((X0 ◇ X0) ◇ X0) X1 (finv3 ((X0 ◇ X0) ◇ X0) ((X0 ◇ X0) ◇ X0)))) = (finv3 X0 (finv2 ((finv0 X0 ((X0 ◇ X0) ◇ X0) (finv3 X0 X0)) ◇ (finv0 ((X0 ◇ X0) ◇ X0) X1 (finv3 ((X0 ◇ X0) ◇ X0) ((X0 ◇ X0) ◇ X0)))) X1)) := superpose eq502 eq1038 -- forward demodulation 1038,502
  have eq1116 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ X1)) = (X0 ◇ (finv1 (finv2 X1 X2) X2)) := superpose eq16 eq31 -- superposition 31,16
  have eq1457 (X0 X1 X2 X3 : G) : (finv1 X2 X3) = (finv0 (finv0 (X0 ◇ X0) X0 X2) (finv1 (finv3 X0 X1) X1) X3) := superpose eq50 eq66 -- superposition 66,50
  have eq1599 (X0 X1 X2 : G) : (finv3 X2 (finv2 X2 X0)) = ((finv1 (finv2 X0 X1) X1) ◇ (X2 ◇ X0)) := superpose eq24 eq473 -- superposition 473,24
  have eq1617 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ X2)) = (finv3 X1 (finv2 X1 (finv1 X2 X0))) := superpose eq17 eq473 -- superposition 473,17
  have eq1662 (X0 X1 : G) : (X0 ◇ X1) = (finv2 X1 (finv3 X0 (finv2 X0 X1))) := superpose eq473 eq20 -- superposition 20,473
  have eq1677 (X0 X1 X2 : G) : (X1 ◇ X2) = (finv0 X0 X2 (finv3 X0 (finv2 X0 X1))) := superpose eq473 eq16 -- superposition 16,473
  have eq1679 (X0 X1 X2 : G) : ((finv3 X0 (finv2 X0 X0)) ◇ (finv2 (X0 ◇ X1) X2)) = X2 := superpose eq473 eq19 -- superposition 19,473
  have eq1965 (X0 X1 X2 : G) : ((finv3 X0 (finv2 X0 X1)) ◇ X2) = (finv0 X1 X2 (finv3 X1 (X0 ◇ X1))) := superpose eq1662 eq1677 -- superposition 1677,1662
  have eq3531 (X0 X1 X2 X3 : G) : (((finv3 X0 (finv2 X0 X0)) ◇ X2) ◇ X3) = (finv0 (X0 ◇ X1) X3 (finv3 (X0 ◇ X1) X2)) := superpose eq473 eq502 -- superposition 502,473
  have eq3598 (X0 X1 X2 : G) : ((finv0 X0 ((X0 ◇ X0) ◇ X1) (finv3 X0 X1)) ◇ (finv2 ((X0 ◇ X0) ◇ X1) X2)) = X2 := superpose eq502 eq19 -- superposition 19,502
  have eq4038 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ X2)) = (((finv1 X2 X0) ◇ X3) ◇ (X1 ◇ X3)) := superpose eq1617 eq473 -- superposition 473,1617
  have eq4500 (X0 X1 X2 X3 : G) : ((finv3 (finv1 (finv3 X1 X2) X2) (finv2 (finv1 (finv3 X1 X2) X2) (finv1 (finv3 X1 X2) X2))) ◇ (finv2 X0 X3)) = X3 := superpose eq124 eq1679 -- superposition 1679,124
  have eq4554 (X0 X1 X2 X3 : G) : ((X2 ◇ ((finv1 (finv3 X1 X2) X2) ◇ (finv3 X1 X2))) ◇ (finv2 X0 X3)) = X3 := superpose eq1617 eq4500 -- forward demodulation 4500,1617
  have eq4579 (X0 X2 X3 : G) : ((X2 ◇ X2) ◇ (finv2 X0 X3)) = X3 := superpose eq17 eq4554 -- forward demodulation 4554,17
  have eq4682 (X0 X1 X2 : G) : (X0 ◇ (finv3 (finv2 X1 X0) X2)) = X2 := superpose eq4579 eq21 -- superposition 21,4579
  have eq4695 (X0 X1 X2 : G) : (finv2 X1 X0) = (finv2 X2 X0) := superpose eq4579 eq20 -- superposition 20,4579
  have eq4702 (X0 X1 X2 : G) : (finv1 (finv2 X1 X0) X0) = (X2 ◇ X2) := superpose eq4579 eq18 -- superposition 18,4579
  have eq4986 (X0 X1 X2 : G) : (finv2 X0 ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq4695 eq20 -- superposition 20,4695
  have eq4987 (X0 X1 X2 X3 : G) : (finv2 X0 ((finv1 (finv2 X1 X2) X2) ◇ X3)) = X3 := superpose eq4695 eq33 -- superposition 33,4695
  have eq5826 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq4702 eq24 -- superposition 24,4702
  have eq5850 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = (finv3 X1 (X0 ◇ X0)) := superpose eq4702 eq62 -- superposition 62,4702
  have eq5917 (X0 X1 X2 X3 : G) : ((finv1 (finv2 X0 X1) X1) ◇ (X2 ◇ X3)) = (finv3 X2 (finv2 X2 X3)) := superpose eq4702 eq473 -- superposition 473,4702
  have eq6020 (X0 X1 X2 X4 : G) : (finv3 X1 X2) = ((((X0 ◇ X0) ◇ X2) ◇ X4) ◇ (X1 ◇ X4)) := superpose eq4702 eq472 -- superposition 472,4702
  have eq6218 (X0 X1 X2 X4 : G) : (finv3 X1 X2) = ((finv0 X0 X4 (finv3 X0 X2)) ◇ (X1 ◇ X4)) := superpose eq502 eq6020 -- forward demodulation 6020,502
  have eq6479 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq5826 eq23 -- superposition 23,5826
  have eq6480 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (finv0 X0 sK2 (finv3 X0 sK1)))) := superpose eq502 eq6479 -- forward demodulation 6479,502
  have eq6584 (X0 : G) : sK0 ≠ (sK1 ◇ ((finv0 X0 sK2 (finv3 X0 sK0)) ◇ (finv0 X0 sK2 (finv3 X0 sK1)))) := superpose eq502 eq6480 -- forward demodulation 6480,502
  have eq6638 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = (finv2 (X0 ◇ X0) (finv3 X1 (X1 ◇ X1))) := superpose eq5826 eq501 -- superposition 501,5826
  have eq6750 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = (finv2 (X0 ◇ X0) ((X1 ◇ X1) ◇ X1)) := superpose eq5850 eq6638 -- forward demodulation 6638,5850
  have eq6778 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq4986 eq6750 -- forward demodulation 6750,4986
  have eq6796 (X0 : G) : sK0 ≠ (sK1 ◇ ((finv0 (finv1 sK2 X0) sK2 (finv3 (finv1 sK2 X0) sK0)) ◇ (finv1 X0 (finv3 (finv1 sK2 X0) sK1)))) := superpose eq57 eq6584 -- superposition 6584,57
  have eq6799 (X0 : G) : sK0 ≠ (sK1 ◇ ((finv1 X0 (finv3 (finv1 sK2 X0) sK0)) ◇ (finv1 X0 (finv3 (finv1 sK2 X0) sK1)))) := superpose eq57 eq6796 -- forward demodulation 6796,57
  have eq6992 (X0 : G) : sK0 ≠ (sK1 ◇ ((finv1 (finv1 (finv3 sK2 X0) X0) (finv3 (sK2 ◇ sK2) sK0)) ◇ (finv1 (finv1 (finv3 sK2 X0) X0) (finv3 (sK2 ◇ sK2) sK1)))) := superpose eq131 eq6799 -- superposition 6799,131
  have eq6998 (X0 : G) : sK0 ≠ (sK1 ◇ ((finv1 (finv1 (finv3 sK2 X0) X0) (finv3 (sK2 ◇ sK2) sK0)) ◇ (finv0 (sK2 ◇ sK2) sK2 (finv3 (sK2 ◇ sK2) sK1)))) := superpose eq128 eq6992 -- forward demodulation 6992,128
  have eq7004 (X0 : G) : sK0 ≠ (sK1 ◇ ((finv1 (finv1 (finv3 sK2 X0) X0) (finv3 (sK2 ◇ sK2) sK0)) ◇ (((finv3 sK2 (finv2 sK2 sK2)) ◇ sK1) ◇ sK2))) := superpose eq3531 eq6998 -- forward demodulation 6998,3531
  have eq7007 : sK0 ≠ (sK1 ◇ ((finv0 (sK2 ◇ sK2) sK2 (finv3 (sK2 ◇ sK2) sK0)) ◇ (((finv3 sK2 (finv2 sK2 sK2)) ◇ sK1) ◇ sK2))) := superpose eq128 eq7004 -- forward demodulation 7004,128
  have eq7009 : sK0 ≠ (sK1 ◇ (finv3 ((finv3 sK2 (finv2 sK2 sK2)) ◇ sK1) sK0)) := superpose eq6218 eq7007 -- forward demodulation 7007,6218
  have eq7214 (X0 : G) : sK0 ≠ (sK1 ◇ (finv3 ((finv3 sK2 (finv2 X0 sK2)) ◇ sK1) sK0)) := superpose eq4695 eq7009 -- superposition 7009,4695
  have eq7631 (X0 X1 X2 : G) : (finv3 X1 (X0 ◇ X0)) = (((finv1 (finv2 (X0 ◇ X0) X2) X2) ◇ X1) ◇ (X0 ◇ X0)) := superpose eq5826 eq477 -- superposition 477,5826
  have eq7711 (X0 X1 X2 X3 X4 : G) : ((finv1 (finv2 (X0 ◇ X0) X4) X4) ◇ X2) = (finv0 (finv0 (X1 ◇ X1) X1 (X0 ◇ X2)) (finv1 (finv3 X1 X3) X3) (finv3 X0 (X0 ◇ X0))) := superpose eq477 eq298 -- superposition 298,477
  have eq7729 (X0 X2 X4 : G) : ((finv1 (finv2 (X0 ◇ X0) X4) X4) ◇ X2) = (finv1 (X0 ◇ X2) (finv3 X0 (X0 ◇ X0))) := superpose eq1457 eq7711 -- forward demodulation 7711,1457
  have eq7806 (X0 X1 X2 : G) : (finv3 X1 (X0 ◇ X0)) = ((finv1 (finv2 (X0 ◇ X0) X2) X2) ◇ X1) := superpose eq6778 eq7631 -- forward demodulation 7631,6778
  have eq7844 (X0 X2 X4 : G) : (finv0 X0 X2 (finv3 X0 (X0 ◇ X0))) = ((finv1 (finv2 (X0 ◇ X0) X4) X4) ◇ X2) := superpose eq28 eq7729 -- forward demodulation 7729,28
  have eq7925 (X0 X2 : G) : (finv0 X0 X2 (finv3 X0 (X0 ◇ X0))) = (finv3 X2 (X0 ◇ X0)) := superpose eq7806 eq7844 -- forward demodulation 7844,7806
  have eq7964 (X0 X2 : G) : ((finv3 X0 (finv2 X0 X0)) ◇ X2) = (finv3 X2 (X0 ◇ X0)) := superpose eq1965 eq7925 -- forward demodulation 7925,1965
  have eq8278 (X0 X1 : G) : (finv3 (X0 ◇ X0) X1) = ((finv3 X1 (X0 ◇ X0)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq5826 eq481 -- superposition 481,5826
  have eq8283 (X0 X1 : G) : (finv3 (X1 ◇ X1) (X0 ◇ (finv2 (X0 ◇ X0) X1))) = ((finv3 X1 (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (finv3 X0 (X0 ◇ X0)))) := superpose eq478 eq481 -- superposition 481,478
  have eq8294 (X0 X1 X2 : G) : (finv3 (((finv1 (finv2 X1 X2) X2) ◇ X1) ◇ ((finv1 (finv2 X1 X2) X2) ◇ X1)) (finv3 X1 X0)) = ((finv3 ((finv1 (finv2 X1 X2) X2) ◇ X1) (((finv1 (finv2 X1 X2) X2) ◇ X1) ◇ ((finv1 (finv2 X1 X2) X2) ◇ X1))) ◇ ((((finv1 (finv2 X1 X2) X2) ◇ X1) ◇ ((finv1 (finv2 X1 X2) X2) ◇ X1)) ◇ X0)) := superpose eq47 eq481 -- superposition 481,47
  have eq8324 (X0 X1 X2 : G) : (finv3 (X0 ◇ X0) X2) = ((finv3 X0 (X0 ◇ X0)) ◇ ((finv1 (finv2 X0 X1) X1) ◇ (X0 ◇ X2))) := superpose eq276 eq481 -- superposition 481,276
  have eq8325 (X0 : G) : (finv3 (X0 ◇ X0) X0) = ((finv3 X0 (X0 ◇ X0)) ◇ (finv3 X0 (finv2 X0 X0))) := superpose eq473 eq481 -- superposition 481,473
  have eq8326 (X0 X1 : G) : (finv3 ((X0 ◇ X0) ◇ (X0 ◇ X0)) X1) = ((finv3 (X0 ◇ X0) ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (finv0 X0 ((X0 ◇ X0) ◇ X1) (finv3 X0 (X0 ◇ X0)))) := superpose eq502 eq481 -- superposition 481,502
  have eq8410 (X0 X1 : G) : (finv3 ((X0 ◇ X0) ◇ (X0 ◇ X0)) X1) = ((finv3 (X0 ◇ X0) ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ ((finv3 X0 (finv2 X0 X0)) ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq1965 eq8326 -- forward demodulation 8326,1965
  have eq8411 (X0 : G) : (finv3 (X0 ◇ X0) X0) = (((X0 ◇ X0) ◇ X0) ◇ (finv3 X0 (finv2 X0 X0))) := superpose eq5850 eq8325 -- forward demodulation 8325,5850
  have eq8412 (X0 X2 : G) : (finv3 (X0 ◇ X0) X2) = ((finv3 X0 (X0 ◇ X0)) ◇ (finv3 X0 (finv2 X0 X2))) := superpose eq5917 eq8324 -- forward demodulation 8324,5917
  have eq8442 (X0 X1 X2 : G) : (finv3 (X2 ◇ ((finv1 (finv2 X1 X2) X2) ◇ (finv2 X1 X2))) (finv3 X1 X0)) = ((finv3 ((finv1 (finv2 X1 X2) X2) ◇ X1) (X2 ◇ ((finv1 (finv2 X1 X2) X2) ◇ (finv2 X1 X2)))) ◇ ((X2 ◇ ((finv1 (finv2 X1 X2) X2) ◇ (finv2 X1 X2))) ◇ X0)) := superpose eq4038 eq8294 -- forward demodulation 8294,4038
  have eq8453 (X0 X1 : G) : (finv3 (X1 ◇ X1) (X0 ◇ (finv2 (X0 ◇ X0) X1))) = ((finv3 X1 (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq5850 eq8283 -- forward demodulation 8283,5850
  have eq8458 (X0 X1 : G) : (finv3 (X0 ◇ X0) X1) = (finv3 X1 (X0 ◇ X0)) := superpose eq6778 eq8278 -- forward demodulation 8278,6778
  have eq8505 (X0 X1 : G) : (finv3 ((X0 ◇ X0) ◇ (X0 ◇ X0)) X1) = ((finv3 (X0 ◇ X0) ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (finv3 ((X0 ◇ X0) ◇ X1) (X0 ◇ X0))) := superpose eq7964 eq8410 -- forward demodulation 8410,7964
  have eq8506 (X0 : G) : (finv2 X0 X0) = (finv3 (X0 ◇ X0) X0) := superpose eq21 eq8411 -- forward demodulation 8411,21
  have eq8507 (X0 X2 : G) : (finv3 (X0 ◇ X0) X2) = (((X0 ◇ X0) ◇ X0) ◇ (finv3 X0 (finv2 X0 X2))) := superpose eq5850 eq8412 -- forward demodulation 8412,5850
  have eq8534 (X0 X1 X2 : G) : (finv3 (X2 ◇ X2) (finv3 X1 X0)) = ((finv3 ((finv1 (finv2 X1 X2) X2) ◇ X1) (X2 ◇ X2)) ◇ ((X2 ◇ X2) ◇ X0)) := superpose eq17 eq8442 -- forward demodulation 8442,17
  have eq8544 (X0 X1 : G) : (finv3 (X1 ◇ X1) (X0 ◇ (finv2 (X0 ◇ X0) X1))) = (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq5850 eq8453 -- forward demodulation 8453,5850
  have eq8576 (X0 X1 : G) : (finv3 ((X0 ◇ X0) ◇ (X0 ◇ X0)) X1) = ((finv3 (X0 ◇ X0) ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (finv3 (X0 ◇ X0) ((X0 ◇ X0) ◇ X1))) := superpose eq8458 eq8505 -- forward demodulation 8505,8458
  have eq8577 (X0 : G) : (finv3 X0 (X0 ◇ X0)) = (finv2 X0 X0) := superpose eq8458 eq8506 -- forward demodulation 8506,8458
  have eq8578 (X0 X2 : G) : (finv2 X0 X2) = (finv3 (X0 ◇ X0) X2) := superpose eq21 eq8507 -- forward demodulation 8507,21
  have eq8599 (X0 X1 X2 : G) : (finv3 (X2 ◇ X2) (finv3 X1 X0)) = ((finv3 (X2 ◇ X2) ((finv1 (finv2 X1 X2) X2) ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)) := superpose eq8458 eq8534 -- forward demodulation 8534,8458
  have eq8607 (X0 X1 : G) : (finv3 (X1 ◇ X1) (X0 ◇ (finv2 (X0 ◇ X0) X1))) = (finv0 X1 ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) (finv3 X1 X1)) := superpose eq502 eq8544 -- forward demodulation 8544,502
  have eq8619 (X0 X1 : G) : (finv3 ((X0 ◇ X0) ◇ (X0 ◇ X0)) X1) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)) ◇ (finv3 (X0 ◇ X0) ((X0 ◇ X0) ◇ X1))) := superpose eq5850 eq8576 -- forward demodulation 8576,5850
  have eq8620 (X0 : G) : ((X0 ◇ X0) ◇ X0) = (finv2 X0 X0) := superpose eq5850 eq8577 -- forward demodulation 8577,5850
  have eq8640 (X0 X1 X2 : G) : (finv3 (X2 ◇ X2) (finv3 X1 X0)) = ((finv2 X2 ((finv1 (finv2 X1 X2) X2) ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)) := superpose eq8578 eq8599 -- forward demodulation 8599,8578
  have eq8648 (X0 X1 : G) : (finv0 X1 ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) (finv3 X1 X1)) = (finv2 X1 (X0 ◇ (finv2 (X0 ◇ X0) X1))) := superpose eq8578 eq8607 -- forward demodulation 8607,8578
  have eq8654 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = (finv3 ((X0 ◇ X0) ◇ (X0 ◇ X0)) X1) := superpose eq21 eq8619 -- forward demodulation 8619,21
  have eq8674 (X0 X1 X2 : G) : (finv3 (X2 ◇ X2) (finv3 X1 X0)) = (X1 ◇ ((X2 ◇ X2) ◇ X0)) := superpose eq4987 eq8640 -- forward demodulation 8640,4987
  have eq8680 (X0 X1 : G) : (finv2 X1 (X0 ◇ (finv2 (X0 ◇ X0) X1))) = (finv0 X1 ((X1 ◇ X1) ◇ (finv2 X0 X0)) (finv3 X1 X1)) := superpose eq8620 eq8648 -- forward demodulation 8648,8620
  have eq8683 (X0 X1 : G) : ((X0 ◇ X0) ◇ X1) = (finv2 (X0 ◇ X0) X1) := superpose eq8578 eq8654 -- forward demodulation 8654,8578
  have eq8700 (X0 X1 X2 : G) : (X1 ◇ ((X2 ◇ X2) ◇ X0)) = (finv2 X2 (finv3 X1 X0)) := superpose eq8578 eq8674 -- forward demodulation 8674,8578
  have eq8706 (X0 X1 : G) : (finv0 X1 X0 (finv3 X1 X1)) = (finv2 X1 (X0 ◇ (finv2 (X0 ◇ X0) X1))) := superpose eq4579 eq8680 -- forward demodulation 8680,4579
  have eq8719 (X0 X1 : G) : (finv0 X1 X0 (finv3 X1 X1)) = (finv2 X1 (X0 ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq8683 eq8706 -- forward demodulation 8706,8683
  have eq8732 (X0 X1 : G) : (finv0 X1 X0 (finv3 X1 X1)) = (finv2 X1 (finv2 X0 (finv3 X0 X1))) := superpose eq8700 eq8719 -- forward demodulation 8719,8700
  have eq9790 (X0 X1 X2 X3 : G) : (finv3 (X0 ◇ X0) X2) = ((finv1 (finv2 (((X0 ◇ X0) ◇ (finv1 (finv2 X0 X1) X1)) ◇ X2) X3) X3) ◇ ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (finv1 (finv2 X0 X1) X1)) ◇ X2))) := superpose eq1116 eq482 -- superposition 482,1116
  have eq9936 (X0 X1 X2 : G) : (finv3 (X0 ◇ X0) X2) = (finv3 (X0 ◇ X0) (finv2 (X0 ◇ X0) (((X0 ◇ X0) ◇ (finv1 (finv2 X0 X1) X1)) ◇ X2))) := superpose eq1599 eq9790 -- forward demodulation 9790,1599
  have eq9992 (X0 X1 X2 : G) : (finv3 (X0 ◇ X0) X2) = (finv2 X0 (finv2 (X0 ◇ X0) (((X0 ◇ X0) ◇ (finv1 (finv2 X0 X1) X1)) ◇ X2))) := superpose eq8578 eq9936 -- forward demodulation 9936,8578
  have eq10020 (X0 X1 X2 : G) : (finv3 (X0 ◇ X0) X2) = (finv2 X0 ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ (finv1 (finv2 X0 X1) X1)) ◇ X2))) := superpose eq8683 eq9992 -- forward demodulation 9992,8683
  have eq10037 (X0 X1 X2 : G) : (finv3 (X0 ◇ X0) X2) = (((X0 ◇ X0) ◇ (finv1 (finv2 X0 X1) X1)) ◇ X2) := superpose eq20 eq10020 -- forward demodulation 10020,20
  have eq10050 (X0 X1 X2 : G) : (finv3 (X0 ◇ X0) X2) = (finv0 X0 X2 (finv3 X0 (finv1 (finv2 X0 X1) X1))) := superpose eq502 eq10037 -- forward demodulation 10037,502
  have eq10055 (X0 X1 X2 : G) : (finv2 X0 X2) = (finv0 X0 X2 (finv3 X0 (finv1 (finv2 X0 X1) X1))) := superpose eq8578 eq10050 -- forward demodulation 10050,8578
  have eq19443 : sK0 ≠ (sK1 ◇ (finv3 (((finv0 sK2 ((sK2 ◇ sK2) ◇ sK2) (finv3 sK2 sK2)) ◇ (finv0 ((sK2 ◇ sK2) ◇ sK2) sK2 (finv3 ((sK2 ◇ sK2) ◇ sK2) ((sK2 ◇ sK2) ◇ sK2)))) ◇ sK1) sK0)) := superpose eq1076 eq7214 -- superposition 7214,1076
  have eq19444 : sK0 ≠ (sK1 ◇ (finv3 (((finv0 sK2 ((sK2 ◇ sK2) ◇ sK2) (finv3 sK2 sK2)) ◇ (finv2 ((sK2 ◇ sK2) ◇ sK2) (finv2 sK2 (finv3 sK2 ((sK2 ◇ sK2) ◇ sK2))))) ◇ sK1) sK0)) := superpose eq8732 eq19443 -- forward demodulation 19443,8732
  have eq19455 : sK0 ≠ (sK1 ◇ (finv3 ((finv2 sK2 (finv3 sK2 ((sK2 ◇ sK2) ◇ sK2))) ◇ sK1) sK0)) := superpose eq3598 eq19444 -- forward demodulation 19444,3598
  have eq19466 : sK0 ≠ (sK1 ◇ (finv3 ((finv2 sK2 (finv3 sK2 (finv2 sK2 sK2))) ◇ sK1) sK0)) := superpose eq8620 eq19455 -- forward demodulation 19455,8620
  have eq19476 : sK0 ≠ (sK1 ◇ (finv3 ((sK2 ◇ sK2) ◇ sK1) sK0)) := superpose eq1662 eq19466 -- forward demodulation 19466,1662
  have eq19509 (X0 : G) : sK0 ≠ (sK1 ◇ (finv3 ((X0 ◇ X0) ◇ sK1) sK0)) := superpose eq5826 eq19476 -- superposition 19476,5826
  have eq19641 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 (((X0 ◇ X0) ◇ (finv1 (finv2 X0 X1) X1)) ◇ sK1) sK0)) := superpose eq276 eq19509 -- superposition 19509,276
  have eq19645 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 (finv0 X0 sK1 (finv3 X0 (finv1 (finv2 X0 X1) X1))) sK0)) := superpose eq502 eq19641 -- forward demodulation 19641,502
  have eq19654 (X0 : G) : sK0 ≠ (sK1 ◇ (finv3 (finv2 X0 sK1) sK0)) := superpose eq10055 eq19645 -- forward demodulation 19645,10055
  subsumption eq19654 eq4682

theorem Equation42323216_implies_Equation129420890 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation129420890 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation129427563_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation129427563 G) : Equation42323216 G := by
  have onto0 (y w : G) : Function.Surjective (fun v => (v ◇ (y ◇ w))) := by
    intro t
    have inj : Function.Injective (fun x : G => ((((y ◇ y) ◇ (((t ◇ t) ◇ y) ◇ x)) ◇ w) ◇ (y ◇ w))) := by
      intro a b hab
      exact (h a y t w).trans
        ((congrArg (fun hole : G => hole) hab).trans (h b y t w).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(((y ◇ y) ◇ (((t ◇ t) ◇ y) ◇ a)) ◇ w), ha⟩
  let finv0 (y w t : G) : G := Classical.choose (onto0 y w t)
  have h0r (y w a : G) : ((finv0 y w a) ◇ (y ◇ w)) = a := Classical.choose_spec (onto0 y w a)
  have h0l (y w a : G) : finv0 y w (a ◇ (y ◇ w)) = a :=
    Finite.injective_iff_surjective.mpr (onto0 y w) (h0r y w (a ◇ (y ◇ w)))
  have onto1 (w : G) : Function.Surjective (fun v => (v ◇ w)) := by
    intro t
    have inj : Function.Injective (fun x : G => (((t ◇ t) ◇ (((t ◇ t) ◇ t) ◇ x)) ◇ w)) := by
      intro a b hab
      exact (h a t t w).trans
        ((congrArg (fun hole : G => (hole ◇ (t ◇ w))) hab).trans (h b t t w).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨((t ◇ t) ◇ (((t ◇ t) ◇ t) ◇ a)), ha⟩
  let finv1 (w t : G) : G := Classical.choose (onto1 w t)
  have h1r (w a : G) : ((finv1 w a) ◇ w) = a := Classical.choose_spec (onto1 w a)
  have h1l (w a : G) : finv1 w (a ◇ w) = a :=
    Finite.injective_iff_surjective.mpr (onto1 w) (h1r w (a ◇ w))
  have onto2 (y : G) : Function.Surjective (fun v => ((y ◇ y) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => ((y ◇ y) ◇ (((t ◇ t) ◇ y) ◇ x))) := by
      intro a b hab
      exact (h a y t t).trans
        ((congrArg (fun hole : G => ((hole ◇ t) ◇ (y ◇ t))) hab).trans (h b y t t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(((t ◇ t) ◇ y) ◇ a), ha⟩
  let finv2 (y t : G) : G := Classical.choose (onto2 y t)
  have h2r (y a : G) : ((y ◇ y) ◇ (finv2 y a)) = a := Classical.choose_spec (onto2 y a)
  have h2l (y a : G) : finv2 y ((y ◇ y) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto2 y) (h2r y ((y ◇ y) ◇ a))
  have onto3 (z y : G) : Function.Surjective (fun v => (((z ◇ z) ◇ y) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => (((z ◇ z) ◇ y) ◇ x)) := by
      intro a b hab
      exact (h a y z t).trans
        ((congrArg (fun hole : G => ((((y ◇ y) ◇ hole) ◇ t) ◇ (y ◇ t))) hab).trans (h b y z t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨a, ha⟩
  let finv3 (z y t : G) : G := Classical.choose (onto3 z y t)
  have h3r (z y a : G) : (((z ◇ z) ◇ y) ◇ (finv3 z y a)) = a := Classical.choose_spec (onto3 z y a)
  have h3l (z y a : G) : finv3 z y (((z ◇ z) ◇ y) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto3 z y) (h3r z y (((z ◇ z) ◇ y) ◇ a))
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq14 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ X0)) ◇ X3) ◇ (X1 ◇ X3)) = X0 := mod_symm (h ..)
  have eq15 (X0 X1 X2 : G) : ((finv0 X0 X1 X2) ◇ (X0 ◇ X1)) = X2 := mod_symm (h0r ..)
  have eq16 (X0 X1 X2 : G) : (finv0 X0 X1 (X2 ◇ (X0 ◇ X1))) = X2 := mod_symm (h0l ..)
  have eq18 (X0 X1 : G) : (finv1 X0 (X1 ◇ X0)) = X1 := mod_symm (h1l ..)
  have eq19 (X0 X1 : G) : ((X0 ◇ X0) ◇ (finv2 X0 X1)) = X1 := mod_symm (h2r ..)
  have eq20 (X0 X1 : G) : (finv2 X0 ((X0 ◇ X0) ◇ X1)) = X1 := mod_symm (h2l ..)
  have eq21 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X1) ◇ (finv3 X0 X1 X2)) = X2 := mod_symm (h3r ..)
  have eq23 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq24 (X0 X1 : G) : (X1 ◇ X1) = (finv1 (finv2 X1 X0) X0) := superpose eq19 eq18 -- superposition 18,19
  have eq28 (X0 X1 X2 : G) : (finv0 X1 X2 X0) = (finv1 (X1 ◇ X2) X0) := superpose eq15 eq18 -- superposition 18,15
  have eq32 (X0 X1 : G) : (finv1 X0 (finv1 (finv2 X0 X1) X1)) = X0 := superpose eq24 eq18 -- superposition 18,24
  have eq48 (X0 X1 X2 : G) : (X0 ◇ (finv3 X1 (finv2 X1 X0) X2)) = X2 := superpose eq19 eq21 -- superposition 21,19
  have eq54 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = (finv1 (finv3 X1 X2 X0) X0) := superpose eq21 eq18 -- superposition 18,21
  have eq76 (X0 X1 X2 : G) : (finv0 (X1 ◇ X1) (finv2 X1 X0) X2) = (finv1 X0 X2) := superpose eq19 eq28 -- superposition 28,19
  have eq94 (X0 X1 X2 : G) : (finv2 (X1 ◇ X1) X0) = (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) := superpose eq19 eq14 -- superposition 14,19
  have eq95 (X0 X1 X2 X3 : G) : (finv3 X2 X1 X0) = ((((X1 ◇ X1) ◇ X0) ◇ X3) ◇ (X1 ◇ X3)) := superpose eq21 eq14 -- superposition 14,21
  have eq97 (X0 X1 X2 X3 : G) : (X0 ◇ (X1 ◇ (finv3 X1 (((X2 ◇ X2) ◇ X1) ◇ X3) X0))) = X3 := superpose eq21 eq14 -- superposition 14,21
  have eq108 (X0 X1 X2 : G) : (X1 ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ X0))) = (finv2 ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X1) ◇ X0)) X0) := superpose eq14 eq20 -- superposition 20,14
  have eq109 (X0 X1 X2 X3 : G) : (finv0 X1 X2 X0) = (((X1 ◇ X1) ◇ (((X3 ◇ X3) ◇ X1) ◇ X0)) ◇ X2) := superpose eq14 eq16 -- superposition 16,14
  have eq148 (X0 X1 X2 : G) : (finv1 (finv3 X1 (finv2 X1 X2) X0) X0) = X2 := superpose eq48 eq18 -- superposition 18,48
  have eq267 (X0 X1 X2 : G) : (finv2 X0 (finv1 (finv3 X0 X1 X2) X2)) = X1 := superpose eq54 eq20 -- superposition 20,54
  have eq670 (X0 X1 X2 X3 : G) : (finv3 X0 X1 X2) = (finv3 X3 X1 X2) := superpose eq95 eq95 -- superposition 95,95
  have eq755 (X0 X1 X2 X3 : G) : (finv2 X3 (finv1 (finv3 X0 X1 X2) X2)) = X1 := superpose eq670 eq267 -- superposition 267,670
  have eq758 (X0 X1 X2 X3 : G) : (X2 ◇ (finv3 X0 (finv2 X1 X2) X3)) = X3 := superpose eq670 eq48 -- superposition 48,670
  have eq841 (X0 X1 X2 : G) : (finv2 X1 X0) = (finv2 X2 X0) := superpose eq148 eq755 -- superposition 755,148
  have eq842 (X0 X1 X2 : G) : (finv2 X2 ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq54 eq755 -- superposition 755,54
  have eq987 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ (finv2 X0 X1)) = X1 := superpose eq841 eq19 -- superposition 19,841
  have eq1118 (X0 X1 X2 : G) : (X1 ◇ X1) = (finv1 X0 ((X2 ◇ X2) ◇ X0)) := superpose eq842 eq24 -- superposition 24,842
  have eq1123 (X0 X1 X2 : G) : (finv1 X1 (finv1 X0 ((X2 ◇ X2) ◇ X0))) = X1 := superpose eq842 eq32 -- superposition 32,842
  have eq1136 (X1 X2 : G) : (finv1 X1 (X2 ◇ X2)) = X1 := superpose eq18 eq1123 -- forward demodulation 1123,18
  have eq1140 (X1 X2 : G) : (X1 ◇ X1) = (X2 ◇ X2) := superpose eq18 eq1118 -- forward demodulation 1118,18
  have eq1330 (X0 X1 X2 X3 : G) : (finv2 X3 (finv3 X0 X1 (X2 ◇ X2))) = X1 := superpose eq1136 eq755 -- superposition 755,1136
  have eq1650 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1140 eq23 -- superposition 23,1140
  have eq1857 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((finv1 (finv3 X0 sK0 X1) X1) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq54 eq1650 -- superposition 1650,54
  have eq1893 (X0 X1 : G) : (X1 ◇ ((X1 ◇ X1) ◇ (finv2 (X0 ◇ X0) ((X0 ◇ X0) ◇ (X0 ◇ X0))))) = (finv2 ((X1 ◇ X1) ◇ (finv2 (X0 ◇ X0) ((X0 ◇ X0) ◇ (X0 ◇ X0)))) ((X0 ◇ X0) ◇ X1)) := superpose eq94 eq108 -- superposition 108,94
  have eq1903 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (finv2 X0 (finv3 ((X2 ◇ X2) ◇ X1) (((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X1)) ◇ X0) (X1 ◇ X1))) := superpose eq97 eq108 -- superposition 108,97
  have eq2014 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ X1)) ◇ X0) := superpose eq1330 eq1903 -- forward demodulation 1903,1330
  have eq2021 (X0 X1 : G) : (X1 ◇ ((X1 ◇ X1) ◇ (finv2 (X0 ◇ X0) ((X0 ◇ X0) ◇ (X0 ◇ X0))))) = X1 := superpose eq842 eq1893 -- forward demodulation 1893,842
  have eq2050 (X0 X1 : G) : (X1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X1 := superpose eq987 eq2021 -- forward demodulation 2021,987
  have eq2073 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((finv1 (finv3 X1 sK0 X2) X2) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1140 eq1857 -- superposition 1857,1140
  have eq2657 (X0 X2 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq54 eq2073 -- superposition 2073,54
  have eq2677 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq1140 eq2050 -- superposition 2050,1140
  have eq2777 (X0 X1 X2 X3 : G) : (finv0 ((X1 ◇ X1) ◇ (X1 ◇ X1)) X2 X3) = (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ ((X0 ◇ X0) ◇ X3)) ◇ X2) := superpose eq2050 eq109 -- superposition 109,2050
  have eq2843 (X1 X2 X3 : G) : (X3 ◇ X2) = (finv0 ((X1 ◇ X1) ◇ (X1 ◇ X1)) X2 X3) := superpose eq2014 eq2777 -- forward demodulation 2777,2014
  have eq2903 (X1 X2 X3 : G) : (X3 ◇ X2) = (finv0 (X1 ◇ X1) X2 X3) := superpose eq2677 eq2843 -- forward demodulation 2843,2677
  have eq2941 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 X0 ((X1 ◇ X1) ◇ sK1) sK0)) := superpose eq95 eq2657 -- superposition 2657,95
  have eq3000 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv3 X2 (finv1 (finv3 X0 sK1 X1) X1) sK0)) := superpose eq54 eq2941 -- superposition 2941,54
  have eq3064 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv3 X2 (finv3 X0 sK1 (X1 ◇ X1)) sK0)) := superpose eq1136 eq3000 -- superposition 3000,1136
  have eq3082 (X0 X1 X2 X3 : G) : (finv1 X1 X3) = (finv0 (X2 ◇ X2) (finv2 X0 X1) X3) := superpose eq841 eq76 -- superposition 76,841
  have eq3097 (X0 X1 X3 : G) : (finv1 X1 X3) = (X3 ◇ (finv2 X0 X1)) := superpose eq2903 eq3082 -- forward demodulation 3082,2903
  have eq3117 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv3 X2 ((((sK1 ◇ sK1) ◇ (X0 ◇ X0)) ◇ X1) ◇ (sK1 ◇ X1)) sK0)) := superpose eq95 eq3064 -- superposition 3064,95
  have eq3121 (X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv3 X2 (((sK1 ◇ sK1) ◇ X1) ◇ (sK1 ◇ X1)) sK0)) := superpose eq2677 eq3117 -- forward demodulation 3117,2677
  have eq3668 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 X1 (X0 ◇ (sK1 ◇ (finv2 sK1 X0))) sK0)) := superpose eq19 eq3121 -- superposition 3121,19
  have eq3698 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 X1 (X0 ◇ (finv1 X0 sK1)) sK0)) := superpose eq3097 eq3668 -- forward demodulation 3668,3097
  have eq3804 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 X1 ((finv2 X0 sK1) ◇ (X0 ◇ X0)) sK0)) := superpose eq24 eq3698 -- superposition 3698,24
  have eq3814 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 X1 (finv2 X0 sK1) sK0)) := superpose eq2677 eq3804 -- forward demodulation 3804,2677
  subsumption eq3814 eq758

theorem Equation42323216_implies_Equation129427563 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation129427563 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation129428290_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation129428290 G) : Equation42323216 G := by
  have onto0 (w y : G) : Function.Surjective (fun v => (v ◇ (w ◇ y))) := by
    intro t
    have inj : Function.Injective (fun x : G => ((((y ◇ y) ◇ (((t ◇ t) ◇ w) ◇ x)) ◇ y) ◇ (w ◇ y))) := by
      intro a b hab
      exact (h a y t w).trans
        ((congrArg (fun hole : G => hole) hab).trans (h b y t w).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(((y ◇ y) ◇ (((t ◇ t) ◇ w) ◇ a)) ◇ y), ha⟩
  let finv0 (w y t : G) : G := Classical.choose (onto0 w y t)
  have h0r (w y a : G) : ((finv0 w y a) ◇ (w ◇ y)) = a := Classical.choose_spec (onto0 w y a)
  have h0l (w y a : G) : finv0 w y (a ◇ (w ◇ y)) = a :=
    Finite.injective_iff_surjective.mpr (onto0 w y) (h0r w y (a ◇ (w ◇ y)))
  have onto1 (y : G) : Function.Surjective (fun v => (v ◇ y)) := by
    intro t
    have inj : Function.Injective (fun x : G => (((y ◇ y) ◇ (((t ◇ t) ◇ t) ◇ x)) ◇ y)) := by
      intro a b hab
      exact (h a y t t).trans
        ((congrArg (fun hole : G => (hole ◇ (t ◇ y))) hab).trans (h b y t t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨((y ◇ y) ◇ (((t ◇ t) ◇ t) ◇ a)), ha⟩
  let finv1 (y t : G) : G := Classical.choose (onto1 y t)
  have h1r (y a : G) : ((finv1 y a) ◇ y) = a := Classical.choose_spec (onto1 y a)
  have h1l (y a : G) : finv1 y (a ◇ y) = a :=
    Finite.injective_iff_surjective.mpr (onto1 y) (h1r y (a ◇ y))
  have onto2 (y : G) : Function.Surjective (fun v => ((y ◇ y) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => ((y ◇ y) ◇ (((t ◇ t) ◇ t) ◇ x))) := by
      intro a b hab
      exact (h a y t t).trans
        ((congrArg (fun hole : G => ((hole ◇ y) ◇ (t ◇ y))) hab).trans (h b y t t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(((t ◇ t) ◇ t) ◇ a), ha⟩
  let finv2 (y t : G) : G := Classical.choose (onto2 y t)
  have h2r (y a : G) : ((y ◇ y) ◇ (finv2 y a)) = a := Classical.choose_spec (onto2 y a)
  have h2l (y a : G) : finv2 y ((y ◇ y) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto2 y) (h2r y ((y ◇ y) ◇ a))
  have onto3 (z w : G) : Function.Surjective (fun v => (((z ◇ z) ◇ w) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => (((z ◇ z) ◇ w) ◇ x)) := by
      intro a b hab
      exact (h a t z w).trans
        ((congrArg (fun hole : G => ((((t ◇ t) ◇ hole) ◇ t) ◇ (w ◇ t))) hab).trans (h b t z w).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨a, ha⟩
  let finv3 (z w t : G) : G := Classical.choose (onto3 z w t)
  have h3r (z w a : G) : (((z ◇ z) ◇ w) ◇ (finv3 z w a)) = a := Classical.choose_spec (onto3 z w a)
  have h3l (z w a : G) : finv3 z w (((z ◇ z) ◇ w) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto3 z w) (h3r z w (((z ◇ z) ◇ w) ◇ a))
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq14 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X1) ◇ (X3 ◇ X1)) = X0 := mod_symm (h ..)
  have eq15 (X0 X1 X2 : G) : ((finv0 X0 X1 X2) ◇ (X0 ◇ X1)) = X2 := mod_symm (h0r ..)
  have eq16 (X0 X1 X2 : G) : (finv0 X0 X1 (X2 ◇ (X0 ◇ X1))) = X2 := mod_symm (h0l ..)
  have eq18 (X0 X1 : G) : (finv1 X0 (X1 ◇ X0)) = X1 := mod_symm (h1l ..)
  have eq19 (X0 X1 : G) : ((X0 ◇ X0) ◇ (finv2 X0 X1)) = X1 := mod_symm (h2r ..)
  have eq20 (X0 X1 : G) : (finv2 X0 ((X0 ◇ X0) ◇ X1)) = X1 := mod_symm (h2l ..)
  have eq21 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X1) ◇ (finv3 X0 X1 X2)) = X2 := mod_symm (h3r ..)
  have eq22 (X0 X1 X2 : G) : (finv3 X0 X1 (((X0 ◇ X0) ◇ X1) ◇ X2)) = X2 := mod_symm (h3l ..)
  have eq23 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq24 (X0 X1 : G) : (X1 ◇ X1) = (finv1 (finv2 X1 X0) X0) := superpose eq19 eq18 -- superposition 18,19
  have eq28 (X0 X1 X2 : G) : (finv0 X1 X2 X0) = (finv1 (X1 ◇ X2) X0) := superpose eq15 eq18 -- superposition 18,15
  have eq32 (X0 X1 : G) : (finv1 X0 (finv1 (finv2 X0 X1) X1)) = X0 := superpose eq24 eq18 -- superposition 18,24
  have eq41 (X0 X1 X2 : G) : (X0 ◇ X1) = (finv0 X0 X1 (finv1 (finv2 (X0 ◇ X1) X2) X2)) := superpose eq24 eq16 -- superposition 16,24
  have eq48 (X0 X1 X2 : G) : (X0 ◇ (finv3 X1 (finv2 X1 X0) X2)) = X2 := superpose eq19 eq21 -- superposition 21,19
  have eq51 (X0 X1 : G) : (finv3 X1 (X1 ◇ X1) X0) = (finv2 (X1 ◇ X1) X0) := superpose eq21 eq20 -- superposition 20,21
  have eq54 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = (finv1 (finv3 X1 X2 X0) X0) := superpose eq21 eq18 -- superposition 18,21
  have eq68 (X0 X1 X2 : G) : (finv3 X1 (finv2 X1 X0) (X0 ◇ X2)) = X2 := superpose eq19 eq22 -- superposition 22,19
  have eq75 (X0 X1 X2 : G) : (finv0 X0 X0 X2) = (finv1 (finv1 (finv2 X0 X1) X1) X2) := superpose eq24 eq28 -- superposition 28,24
  have eq78 (X0 X1 X2 X3 : G) : (finv0 (finv0 X1 X2 X0) (X1 ◇ X2) X3) = (finv1 X0 X3) := superpose eq15 eq28 -- superposition 28,15
  have eq93 (X0 X1 X2 : G) : (finv2 (X2 ◇ X2) X0) = ((((X1 ◇ X1) ◇ X0) ◇ X1) ◇ ((X2 ◇ X2) ◇ X1)) := superpose eq19 eq14 -- superposition 14,19
  have eq94 (X0 X1 X2 X3 : G) : (finv3 X2 X3 X0) = ((((X1 ◇ X1) ◇ X0) ◇ X1) ◇ (X3 ◇ X1)) := superpose eq21 eq14 -- superposition 14,21
  have eq95 (X0 X1 X2 : G) : (X1 ◇ ((X0 ◇ X0) ◇ X1)) = ((((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) := superpose eq14 eq14 -- superposition 14,14
  have eq106 (X0 X1 X2 X3 : G) : (finv0 X1 X2 X0) = (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X1) ◇ X0)) ◇ X2) := superpose eq14 eq16 -- superposition 16,14
  have eq108 (X0 X1 X2 X3 X4 : G) : (finv0 (((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) ◇ X1) (X3 ◇ X1) (X4 ◇ X0)) = X4 := superpose eq14 eq16 -- superposition 16,14
  have eq146 (X0 X1 X2 : G) : (finv1 (finv3 X1 (finv2 X1 X2) X0) X0) = X2 := superpose eq48 eq18 -- superposition 18,48
  have eq148 (X0 X1 X2 X3 : G) : (finv3 X1 X2 X0) = (finv3 X3 (finv2 X3 ((X1 ◇ X1) ◇ X2)) X0) := superpose eq48 eq22 -- superposition 22,48
  have eq164 (X0 X1 X2 X3 : G) : (X2 ◇ X3) = (finv3 X1 (finv2 X1 (finv0 X2 X3 X0)) X0) := superpose eq15 eq68 -- superposition 68,15
  have eq263 (X0 X1 X2 : G) : (finv2 X0 (finv1 (finv3 X0 X1 X2) X2)) = X1 := superpose eq54 eq20 -- superposition 20,54
  have eq662 (X0 X1 X2 X3 : G) : (finv3 X0 X1 X2) = (finv3 X3 X1 X2) := superpose eq94 eq94 -- superposition 94,94
  have eq679 (X0 X1 X2 X3 : G) : (((X3 ◇ X3) ◇ X2) ◇ X3) = (finv0 X1 X3 (finv3 X0 X1 X2)) := superpose eq94 eq16 -- superposition 16,94
  have eq757 (X0 X1 X2 X3 : G) : (finv2 X3 (finv1 (finv3 X0 X1 X2) X2)) = X1 := superpose eq662 eq263 -- superposition 263,662
  have eq760 (X0 X1 X2 X3 : G) : (X2 ◇ (finv3 X0 (finv2 X1 X2) X3)) = X3 := superpose eq662 eq48 -- superposition 48,662
  have eq763 (X0 X1 X2 : G) : (finv3 X0 (X1 ◇ X1) X2) = (finv2 (X1 ◇ X1) X2) := superpose eq662 eq51 -- superposition 51,662
  have eq838 (X0 X1 X2 : G) : (finv2 X1 X0) = (finv2 X2 X0) := superpose eq146 eq757 -- superposition 757,146
  have eq839 (X0 X1 X2 : G) : (finv2 X2 ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq54 eq757 -- superposition 757,54
  have eq889 (X0 X1 X2 X3 : G) : (finv3 X1 (((X3 ◇ X3) ◇ X0) ◇ X2) (finv0 X0 X1 X2)) = X1 := superpose eq106 eq22 -- superposition 22,106
  have eq967 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ (finv2 X0 X1)) = X1 := superpose eq838 eq19 -- superposition 19,838
  have eq1021 (X0 X1 X2 : G) : (finv0 X1 X2 ((X0 ◇ X0) ◇ X1)) = (((X2 ◇ X2) ◇ (finv2 (X0 ◇ X0) (X1 ◇ X1))) ◇ X2) := superpose eq93 eq106 -- superposition 106,93
  have eq1022 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((((X2 ◇ X2) ◇ (finv2 (X0 ◇ X0) (X1 ◇ X1))) ◇ X2) ◇ (X1 ◇ X2)) := superpose eq93 eq14 -- superposition 14,93
  have eq1068 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = (((X1 ◇ X1) ◇ X2) ◇ (X1 ◇ X2)) := superpose eq967 eq1022 -- forward demodulation 1022,967
  have eq1069 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X2) = (finv0 X1 X2 ((X0 ◇ X0) ◇ X1)) := superpose eq967 eq1021 -- forward demodulation 1021,967
  have eq1122 (X0 X1 X2 : G) : (X1 ◇ X1) = (finv1 X0 ((X2 ◇ X2) ◇ X0)) := superpose eq839 eq24 -- superposition 24,839
  have eq1127 (X0 X1 X2 : G) : (finv1 X1 (finv1 X0 ((X2 ◇ X2) ◇ X0))) = X1 := superpose eq839 eq32 -- superposition 32,839
  have eq1140 (X1 X2 : G) : (finv1 X1 (X2 ◇ X2)) = X1 := superpose eq18 eq1127 -- forward demodulation 1127,18
  have eq1144 (X1 X2 : G) : (X1 ◇ X1) = (X2 ◇ X2) := superpose eq18 eq1122 -- forward demodulation 1122,18
  have eq1324 (X0 X1 X2 : G) : (X0 ◇ X1) = (finv0 X0 X1 (X2 ◇ X2)) := superpose eq1140 eq28 -- superposition 28,1140
  have eq1657 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq1144 eq23 -- superposition 23,1144
  have eq1758 (X0 : G) : ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) = (finv2 ((X0 ◇ X0) ◇ (X0 ◇ X0)) ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq95 eq93 -- superposition 93,95
  have eq1798 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq839 eq1758 -- forward demodulation 1758,839
  have eq1860 (X0 : G) : sK0 ≠ (sK1 ◇ (finv3 X0 ((sK2 ◇ sK2) ◇ sK1) sK0)) := superpose eq94 eq1657 -- superposition 1657,94
  have eq1911 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 X1 ((X0 ◇ X0) ◇ sK1) sK0)) := superpose eq1144 eq1860 -- superposition 1860,1144
  have eq1958 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv3 X2 (finv1 (finv3 X0 sK1 X1) X1) sK0)) := superpose eq54 eq1911 -- superposition 1911,54
  have eq2006 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv3 X2 (finv3 X0 sK1 (X1 ◇ X1)) sK0)) := superpose eq1140 eq1958 -- superposition 1958,1140
  have eq2043 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (finv3 X2 (finv3 X3 sK1 (finv1 (finv2 X0 X1) X1)) sK0)) := superpose eq24 eq2006 -- superposition 2006,24
  have eq2334 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (finv3 X2 (finv3 X3 sK1 (finv2 X0 (X1 ◇ X1))) sK0)) := superpose eq1140 eq2043 -- superposition 2043,1140
  have eq2430 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (finv3 X3 ((((X0 ◇ X0) ◇ (finv2 X1 (X2 ◇ X2))) ◇ X0) ◇ (sK1 ◇ X0)) sK0)) := superpose eq94 eq2334 -- superposition 2334,94
  have eq2434 (X0 X2 X3 : G) : sK0 ≠ (sK1 ◇ (finv3 X3 (((X2 ◇ X2) ◇ X0) ◇ (sK1 ◇ X0)) sK0)) := superpose eq967 eq2430 -- forward demodulation 2430,967
  have eq2798 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (finv3 X1 (((X2 ◇ X2) ◇ sK1) ◇ (X0 ◇ X0)) sK0)) := superpose eq1144 eq2434 -- superposition 2434,1144
  have eq3694 (X0 X1 X2 X3 : G) : (X2 ◇ X3) = (finv0 X2 X3 (finv1 (finv2 X0 X1) X1)) := superpose eq838 eq41 -- superposition 41,838
  have eq5004 (X0 X1 X2 X3 : G) : (X0 ◇ X1) = (finv3 X2 (finv2 X2 ((X0 ◇ X0) ◇ X1)) ((X3 ◇ X3) ◇ X0)) := superpose eq1069 eq164 -- superposition 164,1069
  have eq5034 (X0 X1 X3 : G) : (X0 ◇ X1) = (finv3 X0 X1 ((X3 ◇ X3) ◇ X0)) := superpose eq148 eq5004 -- forward demodulation 5004,148
  have eq6713 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (finv3 X3 (finv0 X0 (X1 ◇ X1) (finv3 X2 X0 sK1)) sK0)) := superpose eq679 eq2798 -- superposition 2798,679
  have eq6928 (X0 X1 : G) : (finv3 X1 ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) (finv0 (X0 ◇ X0) X1 (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (X0 ◇ X0)))) = X1 := superpose eq95 eq889 -- superposition 889,95
  have eq7013 (X0 X1 : G) : (finv3 X1 ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ X1)) = X1 := superpose eq1069 eq6928 -- forward demodulation 6928,1069
  have eq7030 (X0 X1 : G) : (X1 ◇ ((X0 ◇ X0) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0)))) = X1 := superpose eq5034 eq7013 -- forward demodulation 7013,5034
  have eq7031 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq1798 eq7030 -- forward demodulation 7030,1798
  have eq7057 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (finv3 X3 (finv1 X0 (finv3 X1 (finv0 X2 X2 X0) sK1)) sK0)) := superpose eq78 eq6713 -- superposition 6713,78
  have eq7511 (X0 X1 X2 X3 : G) : (finv0 (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) (X2 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) (X3 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)))) = X3 := superpose eq1068 eq108 -- superposition 108,1068
  have eq7512 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) = (finv0 X2 (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2)) (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq1068 eq106 -- superposition 106,1068
  have eq7620 (X0 X1 X2 : G) : (X2 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) = (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq1324 eq7512 -- forward demodulation 7512,1324
  have eq7621 (X0 X1 X2 X3 : G) : (finv0 (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) (X2 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) X3) = X3 := superpose eq7031 eq7511 -- forward demodulation 7511,7031
  have eq7739 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = (X2 ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) := superpose eq7031 eq7620 -- forward demodulation 7620,7031
  have eq7740 (X0 X1 X2 X3 : G) : (finv0 (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (((X1 ◇ X1) ◇ X2) ◇ ((X1 ◇ X1) ◇ X2))) X2 X3) = X3 := superpose eq7031 eq7621 -- forward demodulation 7621,7031
  have eq7770 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq7031 eq7739 -- forward demodulation 7739,7031
  have eq7771 (X0 X1 X2 X3 : G) : (finv0 ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) X2 X3) = X3 := superpose eq7031 eq7740 -- forward demodulation 7740,7031
  have eq7783 (X2 X3 : G) : (finv0 X2 X2 X3) = X3 := superpose eq7770 eq7771 -- forward demodulation 7771,7770
  have eq7800 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (finv3 X4 (finv0 X0 X0 (finv3 X1 (finv0 X2 X2 (finv1 (finv2 X0 X3) X3)) sK1)) sK0)) := superpose eq75 eq7057 -- superposition 7057,75
  have eq7807 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (finv3 X4 (finv3 X1 (finv0 X2 X2 (finv1 (finv2 X0 X3) X3)) sK1) sK0)) := superpose eq7783 eq7800 -- forward demodulation 7800,7783
  have eq7816 (X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ (finv3 X4 (finv3 X1 (X2 ◇ X2) sK1) sK0)) := superpose eq3694 eq7807 -- forward demodulation 7807,3694
  have eq7819 (X2 X4 : G) : sK0 ≠ (sK1 ◇ (finv3 X4 (finv2 (X2 ◇ X2) sK1) sK0)) := superpose eq763 eq7816 -- forward demodulation 7816,763
  subsumption eq7819 eq760

theorem Equation42323216_implies_Equation129428290 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation129428290 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

set_option maxHeartbeats 1500000 in
theorem Equation157258878_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation157258878 G) : Equation42323216 G := by
  have onto1 (w y z : G) : Function.Surjective (fun v => (v ◇ (((w ◇ w) ◇ y) ◇ z))) := by
    intro t
    have inj : Function.Injective (fun x : G => (((y ◇ y) ◇ (z ◇ x)) ◇ (((w ◇ w) ◇ y) ◇ z))) := by
      intro a b hab
      exact (h a y z w).trans
        ((congrArg (fun hole : G => (hole ◇ y)) hab).trans (h b y z w).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨((y ◇ y) ◇ (z ◇ a)), ha⟩
  let finv1 (w y z t : G) : G := Classical.choose (onto1 w y z t)
  have h1r (w y z a : G) : ((finv1 w y z a) ◇ (((w ◇ w) ◇ y) ◇ z)) = a := Classical.choose_spec (onto1 w y z a)
  have h1l (w y z a : G) : finv1 w y z (a ◇ (((w ◇ w) ◇ y) ◇ z)) = a :=
    Finite.injective_iff_surjective.mpr (onto1 w y z) (h1r w y z (a ◇ (((w ◇ w) ◇ y) ◇ z)))
  have onto2 (y : G) : Function.Surjective (fun v => ((y ◇ y) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => ((y ◇ y) ◇ (t ◇ x))) := by
      intro a b hab
      exact (h a y t t).trans
        ((congrArg (fun hole : G => ((hole ◇ (((t ◇ t) ◇ y) ◇ t)) ◇ y)) hab).trans (h b y t t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(t ◇ a), ha⟩
  let finv2 (y t : G) : G := Classical.choose (onto2 y t)
  have h2r (y a : G) : ((y ◇ y) ◇ (finv2 y a)) = a := Classical.choose_spec (onto2 y a)
  have h2l (y a : G) : finv2 y ((y ◇ y) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto2 y) (h2r y ((y ◇ y) ◇ a))
  have onto3 (z : G) : Function.Surjective (fun v => (z ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => (z ◇ x)) := by
      intro a b hab
      exact (h a t z t).trans
        ((congrArg (fun hole : G => ((((t ◇ t) ◇ hole) ◇ (((t ◇ t) ◇ t) ◇ z)) ◇ t)) hab).trans (h b t z t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨a, ha⟩
  let finv3 (z t : G) : G := Classical.choose (onto3 z t)
  have h3r (z a : G) : (z ◇ (finv3 z a)) = a := Classical.choose_spec (onto3 z a)
  have h3l (z a : G) : finv3 z (z ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto3 z) (h3r z (z ◇ a))
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq12 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)) ◇ X1) = X0 := mod_symm (h ..)
  have eq13 (X0 X1 X2 X3 : G) : ((finv1 X0 X1 X2 X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) = X3 := mod_symm (h1r ..)
  have eq14 (X0 X1 X2 X3 : G) : (finv1 X0 X1 X2 (X3 ◇ (((X0 ◇ X0) ◇ X1) ◇ X2))) = X3 := mod_symm (h1l ..)
  have eq15 (X0 X1 : G) : ((X0 ◇ X0) ◇ (finv2 X0 X1)) = X1 := mod_symm (h2r ..)
  have eq16 (X0 X1 : G) : (finv2 X0 ((X0 ◇ X0) ◇ X1)) = X1 := mod_symm (h2l ..)
  have eq17 (X0 X1 : G) : (X0 ◇ (finv3 X0 X1)) = X1 := mod_symm (h3r ..)
  have eq18 (X0 X1 : G) : (finv3 X0 (X0 ◇ X1)) = X1 := mod_symm (h3l ..)
  have eq19 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq20 (X0 X1 : G) : (finv2 X1 X0) = (finv3 (X1 ◇ X1) X0) := superpose eq15 eq18 -- superposition 18,15
  have eq22 (X0 X1 X2 X3 : G) : ((finv1 X1 (finv2 X1 X0) X2 X3) ◇ (X0 ◇ X2)) = X3 := superpose eq15 eq13 -- superposition 13,15
  have eq24 (X0 X1 X2 : G) : ((finv1 X1 (X1 ◇ X1) (finv2 (X1 ◇ X1) X0) X2) ◇ X0) = X2 := superpose eq15 eq13 -- superposition 13,15
  have eq25 (X0 X1 X2 X3 : G) : ((finv1 X1 X2 (finv3 ((X1 ◇ X1) ◇ X2) X0) X3) ◇ X0) = X3 := superpose eq17 eq13 -- superposition 13,17
  have eq31 (X0 X1 X2 X3 : G) : (finv1 X1 (finv2 X1 X0) X2 (X3 ◇ (X0 ◇ X2))) = X3 := superpose eq15 eq14 -- superposition 14,15
  have eq34 (X0 X1 X2 X3 : G) : (finv1 X1 X2 (finv3 ((X1 ◇ X1) ◇ X2) X0) (X3 ◇ X0)) = X3 := superpose eq17 eq14 -- superposition 14,17
  have eq45 (X0 X1 X2 X3 : G) : (finv3 X2 X0) = ((((X1 ◇ X1) ◇ X0) ◇ (((X3 ◇ X3) ◇ X1) ◇ X2)) ◇ X1) := superpose eq17 eq12 -- superposition 12,17
  have eq46 (X0 X1 X2 X3 : G) : (finv2 X2 X0) = ((((X1 ◇ X1) ◇ X0) ◇ (((X3 ◇ X3) ◇ X1) ◇ (X2 ◇ X2))) ◇ X1) := superpose eq15 eq12 -- superposition 12,15
  have eq52 (X0 X1 X2 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((finv2 (X1 ◇ X1) X0) ◇ X2)) ◇ X0) ◇ (X1 ◇ X1)) = X2 := superpose eq15 eq12 -- superposition 12,15
  have eq54 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((finv3 ((X2 ◇ X2) ◇ X1) X0) ◇ X3)) ◇ X0) ◇ X1) = X3 := superpose eq17 eq12 -- superposition 12,17
  have eq63 (X0 X1 X2 X3 : G) : (finv1 X1 (finv2 X1 (X2 ◇ X2)) (finv2 X2 X0) (X3 ◇ X0)) = X3 := superpose eq15 eq31 -- superposition 31,15
  have eq104 (X0 X1 X2 X3 X4 X5 : G) : ((finv1 X1 (finv2 X1 (finv1 X2 X3 (finv3 ((X2 ◇ X2) ◇ X3) X4) X0)) X4 X5) ◇ X0) = X5 := superpose eq25 eq22 -- superposition 22,25
  have eq107 (X0 X1 X2 X3 X4 X5 : G) : (finv1 X1 (finv2 X1 X2) X3 X0) = (finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) (X2 ◇ X3)) X0) := superpose eq25 eq31 -- superposition 31,25
  have eq166 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (finv1 X1 X2 (finv3 ((X1 ◇ X1) ◇ X2) (finv2 X3 X0)) X0) := superpose eq15 eq34 -- superposition 34,15
  have eq249 (X0 X1 X2 X3 : G) : (finv3 X1 (finv2 X2 X0)) = ((X0 ◇ (((X3 ◇ X3) ◇ X2) ◇ X1)) ◇ X2) := superpose eq15 eq45 -- superposition 45,15
  have eq253 (X0 X1 X2 X3 : G) : (finv3 X1 X2) = (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2) ◇ ((finv3 X0 X0) ◇ X1)) ◇ (X3 ◇ X3)) := superpose eq45 eq45 -- superposition 45,45
  have eq261 (X0 X1 X2 X3 : G) : (X3 ◇ ((((X0 ◇ X0) ◇ X1) ◇ (((X2 ◇ X2) ◇ X0) ◇ X3)) ◇ X0)) = X1 := superpose eq45 eq17 -- superposition 17,45
  have eq271 (X0 X1 X2 X3 : G) : ((finv1 (X1 ◇ X1) (((X2 ◇ X2) ◇ X1) ◇ X0) X1 X3) ◇ (finv3 X0 (X1 ◇ X1))) = X3 := superpose eq45 eq13 -- superposition 13,45
  have eq274 (X0 X1 X2 X3 : G) : ((finv1 (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) (X1 ◇ X1) X2 X3) ◇ ((finv3 X0 X0) ◇ X2)) = X3 := superpose eq45 eq13 -- superposition 13,45
  have eq282 (X0 X1 X2 X3 : G) : (finv3 (((X2 ◇ X2) ◇ X1) ◇ (((X3 ◇ X3) ◇ X2) ◇ X0)) (finv3 X0 X1)) = X2 := superpose eq45 eq18 -- superposition 18,45
  have eq353 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((finv3 (finv3 X0 X0) X2) ◇ X3)) ◇ X2) ◇ (X1 ◇ X1)) = X3 := superpose eq45 eq54 -- superposition 54,45
  have eq432 (X0 X1 X2 X3 : G) : (finv2 X1 (finv2 X2 X0)) = ((X0 ◇ (((X3 ◇ X3) ◇ X2) ◇ (X1 ◇ X1))) ◇ X2) := superpose eq15 eq46 -- superposition 46,15
  have eq436 (X0 X1 X2 X3 : G) : (finv2 X1 X2) = (((((finv2 X3 X0) ◇ (finv2 X3 X0)) ◇ X2) ◇ (X0 ◇ (X1 ◇ X1))) ◇ (finv2 X3 X0)) := superpose eq15 eq46 -- superposition 46,15
  have eq437 (X0 X1 X2 X3 : G) : (finv2 X1 X2) = (((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ X2) ◇ ((finv3 X0 X0) ◇ (X1 ◇ X1))) ◇ (X3 ◇ X3)) := superpose eq45 eq46 -- superposition 46,45
  have eq468 (X0 X1 X2 X3 : G) : (finv1 (X1 ◇ X1) (((X2 ◇ X2) ◇ X1) ◇ (X0 ◇ X0)) X1 (X3 ◇ (finv2 X0 (X1 ◇ X1)))) = X3 := superpose eq46 eq14 -- superposition 14,46
  have eq472 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X2 ◇ X3)) ◇ ((finv2 X0 (X0 ◇ X0)) ◇ X2)) ◇ (X1 ◇ X1)) = X3 := superpose eq46 eq12 -- superposition 12,46
  have eq594 (X0 X1 X2 X3 : G) : ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((finv2 (X2 ◇ X2) X3) ◇ X0)) ◇ X3) = (finv1 X1 (finv2 X1 X2) X2 X0) := superpose eq52 eq31 -- superposition 31,52
  have eq961 (X0 X1 X2 X3 : G) : (finv2 X2 X0) = (X3 ◇ ((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ X2)) := superpose eq249 eq17 -- superposition 17,249
  have eq991 (X0 X1 X2 X3 : G) : (finv3 (X2 ◇ (((X3 ◇ X3) ◇ X1) ◇ X0)) (finv3 X0 (finv2 X1 X2))) = X1 := superpose eq249 eq18 -- superposition 18,249
  have eq1485 (X0 X1 X2 X3 : G) : (finv2 (finv2 X1 X0) X2) = (X3 ◇ ((X2 ◇ (X0 ◇ X3)) ◇ (finv2 X1 X0))) := superpose eq15 eq961 -- superposition 961,15
  have eq1640 (X0 X1 X2 : G) : (finv1 (X0 ◇ X0) (((X1 ◇ X1) ◇ X0) ◇ X2) X0 (X0 ◇ X0)) = X2 := superpose eq261 eq14 -- superposition 14,261
  have eq1736 (X0 X1 X2 X3 : G) : (finv3 X0 (finv3 X3 (finv2 X2 (finv1 X1 X2 X3 X0)))) = X2 := superpose eq13 eq991 -- superposition 991,13
  have eq1864 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (finv3 X2 (finv2 X0 (finv1 X3 X0 X2 X1))) := superpose eq1736 eq17 -- superposition 17,1736
  have eq1874 (X0 X1 X2 X3 : G) : (finv2 X1 (finv3 X2 (finv2 X0 (finv1 X3 X0 X2 (X1 ◇ X1))))) = X0 := superpose eq1736 eq20 -- superposition 20,1736
  have eq1966 (X0 X1 X2 X3 : G) : (finv2 X1 (finv1 X3 X1 X2 X0)) = (X2 ◇ (X0 ◇ X1)) := superpose eq1864 eq17 -- superposition 17,1864
  have eq2068 (X0 X1 X2 X3 : G) : (finv1 X3 X2 X0 X1) = ((X2 ◇ X2) ◇ (X0 ◇ (X1 ◇ X2))) := superpose eq1966 eq15 -- superposition 15,1966
  have eq4006 (X0 X1 : G) : (finv2 (X1 ◇ X1) X0) = (finv1 ((X1 ◇ X1) ◇ (X1 ◇ X1)) X0 (X1 ◇ X1) ((X1 ◇ X1) ◇ (X1 ◇ X1))) := superpose eq15 eq1640 -- superposition 1640,15
  have eq4007 (X0 X1 X2 : G) : (finv3 ((X2 ◇ X2) ◇ X1) X0) = (finv1 (X1 ◇ X1) X0 X1 (X1 ◇ X1)) := superpose eq17 eq1640 -- superposition 1640,17
  have eq4032 (X0 X1 X2 : G) : (finv3 ((X2 ◇ X2) ◇ X1) X0) = ((X0 ◇ X0) ◇ (X1 ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq2068 eq4007 -- forward demodulation 4007,2068
  have eq4033 (X0 X1 : G) : (finv2 (X1 ◇ X1) X0) = ((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0))) := superpose eq2068 eq4006 -- forward demodulation 4006,2068
  have eq4510 (X0 X1 X2 X3 X4 X5 : G) : ((finv1 (finv2 X3 X2) (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ (finv2 X3 X2))) X4 X5) ◇ (X1 ◇ X4)) = X5 := superpose eq1485 eq22 -- superposition 22,1485
  have eq4527 (X0 X1 X2 X3 X4 X5 : G) : ((finv2 X3 X2) ◇ (finv2 X3 X2)) = (finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ (finv2 X3 X2)))) X1) := superpose eq1485 eq166 -- superposition 166,1485
  have eq4717 (X0 X1 X2 X3 X4 X5 : G) : ((finv2 X3 X2) ◇ (finv2 X3 X2)) = ((X5 ◇ X5) ◇ ((finv3 ((X4 ◇ X4) ◇ X5) (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ (finv2 X3 X2)))) ◇ (X1 ◇ X5))) := superpose eq2068 eq4527 -- forward demodulation 4527,2068
  have eq4732 (X0 X1 X2 X3 X4 X5 : G) : ((((X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ (finv2 X3 X2))) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ (finv2 X3 X2)))) ◇ (X4 ◇ (X5 ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ (finv2 X3 X2)))))) ◇ (X1 ◇ X4)) = X5 := superpose eq2068 eq4510 -- forward demodulation 4510,2068
  have eq4768 (X0 X1 X2 X3 X5 : G) : ((finv2 X3 X2) ◇ (finv2 X3 X2)) = ((X5 ◇ X5) ◇ ((((X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ (finv2 X3 X2))) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ (finv2 X3 X2)))) ◇ (X5 ◇ ((X5 ◇ X5) ◇ (X0 ◇ ((X1 ◇ (X2 ◇ X0)) ◇ (finv2 X3 X2)))))) ◇ (X1 ◇ X5))) := superpose eq4032 eq4717 -- forward demodulation 4717,4032
  have eq4792 (X2 X3 X5 : G) : ((X5 ◇ X5) ◇ (X5 ◇ X5)) = ((finv2 X3 X2) ◇ (finv2 X3 X2)) := superpose eq4732 eq4768 -- forward demodulation 4768,4732
  have eq5194 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X1 ◇ X1)) := superpose eq1874 eq4792 -- superposition 4792,1874
  have eq6046 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq5194 eq5194 -- superposition 5194,5194
  have eq6053 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (finv2 X1 X2)) = X2 := superpose eq5194 eq15 -- superposition 15,5194
  have eq6055 (X0 X1 X2 : G) : (finv2 X1 X2) = (finv3 ((X0 ◇ X0) ◇ (X0 ◇ X0)) X2) := superpose eq5194 eq20 -- superposition 20,5194
  have eq6121 (X0 X1 : G) : (finv3 X1 ((X0 ◇ X0) ◇ (X0 ◇ X0))) = X1 := superpose eq5194 eq18 -- superposition 18,5194
  have eq6146 (X0 X1 X2 X3 : G) : (X2 ◇ X3) = (finv1 X1 (finv2 X1 X2) X3 ((X0 ◇ X0) ◇ (X0 ◇ X0))) := superpose eq5194 eq31 -- superposition 31,5194
  have eq6222 (X0 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ sK1) ◇ sK2))) := superpose eq5194 eq19 -- superposition 19,5194
  have eq6233 (X0 X1 : G) : (X1 ◇ X1) = (finv2 X1 (X0 ◇ X0)) := superpose eq5194 eq16 -- superposition 16,5194
  have eq6515 (X0 X1 X2 X3 : G) : (X2 ◇ X3) = (((finv2 X1 X2) ◇ (finv2 X1 X2)) ◇ (X3 ◇ (((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ (finv2 X1 X2)))) := superpose eq2068 eq6146 -- forward demodulation 6146,2068
  have eq6563 (X0 X1 X2 : G) : (finv2 X1 X2) = (finv2 (X0 ◇ X0) X2) := superpose eq20 eq6055 -- forward demodulation 6055,20
  have eq6632 (X1 X2 X3 : G) : (X2 ◇ X3) = (((finv2 X1 X2) ◇ (finv2 X1 X2)) ◇ (X3 ◇ X2)) := superpose eq6053 eq6515 -- forward demodulation 6515,6053
  have eq6888 (X0 X1 X2 X3 X4 X5 : G) : (finv2 X4 (finv1 X0 (finv2 X0 X1) X2 X3)) = ((finv3 ((X5 ◇ X5) ◇ X4) (X1 ◇ X2)) ◇ (X3 ◇ X4)) := superpose eq107 eq1966 -- superposition 1966,107
  have eq6913 (X0 X1 X2 X3 X4 : G) : (finv2 X4 (finv1 X0 (finv2 X0 X1) X2 X3)) = ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ ((X4 ◇ X4) ◇ (X1 ◇ X2)))) ◇ (X3 ◇ X4)) := superpose eq4032 eq6888 -- forward demodulation 6888,4032
  have eq7050 (X0 X1 X2 X3 X4 : G) : (finv2 X4 (((finv2 X0 X1) ◇ (finv2 X0 X1)) ◇ (X2 ◇ (X3 ◇ (finv2 X0 X1))))) = ((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X4 ◇ ((X4 ◇ X4) ◇ (X1 ◇ X2)))) ◇ (X3 ◇ X4)) := superpose eq2068 eq6913 -- forward demodulation 6913,2068
  have eq7350 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((((finv2 X0 X1) ◇ (finv2 X0 X1)) ◇ sK0) ◇ sK2) ◇ ((((finv2 X0 X1) ◇ (finv2 X0 X1)) ◇ sK1) ◇ sK2))) := superpose eq4792 eq6222 -- superposition 6222,4792
  have eq8286 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (finv2 X1 X2)) = X2 := superpose eq6046 eq15 -- superposition 15,6046
  have eq8287 (X0 X1 X2 : G) : (finv2 X1 ((X0 ◇ X0) ◇ X2)) = X2 := superpose eq6046 eq16 -- superposition 16,6046
  have eq8444 (X0 X1 X2 : G) : (X1 ◇ X1) = (finv3 (X0 ◇ X0) (finv3 X2 X2)) := superpose eq6046 eq282 -- superposition 282,6046
  have eq8445 (X0 X1 X2 : G) : (X1 ◇ ((X0 ◇ X0) ◇ (X2 ◇ X2))) = X1 := superpose eq6046 eq261 -- superposition 261,6046
  have eq8492 (X0 X1 X2 : G) : (X1 ◇ X1) = (finv2 X0 (finv3 X2 X2)) := superpose eq20 eq8444 -- forward demodulation 8444,20
  have eq9577 (X0 X1 X2 : G) : (finv2 X0 X1) = (finv2 X2 X1) := superpose eq6563 eq6563 -- superposition 6563,6563
  have eq11265 (X0 X1 X2 X3 : G) : ((finv1 ((X1 ◇ X1) ◇ (X1 ◇ X1)) X0 (X1 ◇ X1) X3) ◇ (finv3 (finv2 X2 X0) ((X1 ◇ X1) ◇ (X1 ◇ X1)))) = X3 := superpose eq8286 eq271 -- superposition 271,8286
  have eq11328 (X0 X1 X2 X3 : G) : ((finv1 ((X1 ◇ X1) ◇ (X1 ◇ X1)) X0 (X1 ◇ X1) X3) ◇ (finv2 X2 X0)) = X3 := superpose eq6121 eq11265 -- forward demodulation 11265,6121
  have eq11372 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X3 ◇ X0))) ◇ (finv2 X2 X0)) = X3 := superpose eq2068 eq11328 -- forward demodulation 11328,2068
  have eq13898 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X0 (finv3 X1 X1)) ◇ sK0) ◇ sK2) ◇ (((finv2 X0 (finv3 X1 X1)) ◇ sK1) ◇ sK2))) := superpose eq8492 eq7350 -- superposition 7350,8492
  have eq15044 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X3 ((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (finv2 X2 X0))) ◇ X2)) ◇ sK0) ◇ sK2) ◇ (((finv2 X3 ((X0 ◇ (((X1 ◇ X1) ◇ X2) ◇ (finv2 X2 X0))) ◇ X2)) ◇ sK1) ◇ sK2))) := superpose eq249 eq13898 -- superposition 13898,249
  have eq15261 (X0 X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X1 ((X2 ◇ (X0 ◇ (finv2 (finv2 X4 X0) X2))) ◇ (finv2 X4 X0))) ◇ sK0) ◇ sK2) ◇ (((finv2 X1 ((X2 ◇ (X0 ◇ (finv2 (finv2 X4 X0) X2))) ◇ (finv2 X4 X0))) ◇ sK1) ◇ sK2))) := superpose eq8286 eq15044 -- superposition 15044,8286
  have eq15503 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X2 ((X1 ◇ (X3 ◇ (finv2 X0 X1))) ◇ (finv2 X4 X3))) ◇ sK0) ◇ sK2) ◇ (((finv2 X2 ((X1 ◇ (X3 ◇ (finv2 X0 X1))) ◇ (finv2 X4 X3))) ◇ sK1) ◇ sK2))) := superpose eq9577 eq15261 -- superposition 15261,9577
  have eq15990 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X1 ((X2 ◇ X0) ◇ (finv2 X8 (finv1 X3 (finv2 X3 (finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2))) X6 X0)))) ◇ sK0) ◇ sK2) ◇ (((finv2 X1 ((X2 ◇ X0) ◇ (finv2 X8 (finv1 X3 (finv2 X3 (finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2))) X6 X0)))) ◇ sK1) ◇ sK2))) := superpose eq104 eq15503 -- superposition 15503,104
  have eq16034 (X0 X1 X2 X3 X4 X5 X6 X7 X8 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X1 ((X2 ◇ X0) ◇ (finv2 X8 (((finv2 X3 (finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2))) ◇ (finv2 X3 (finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2)))) ◇ (X6 ◇ (X0 ◇ (finv2 X3 (finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2))))))))) ◇ sK0) ◇ sK2) ◇ (((finv2 X1 ((X2 ◇ X0) ◇ (finv2 X8 (((finv2 X3 (finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2))) ◇ (finv2 X3 (finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2)))) ◇ (X6 ◇ (X0 ◇ (finv2 X3 (finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2))))))))) ◇ sK1) ◇ sK2))) := superpose eq2068 eq15990 -- forward demodulation 15990,2068
  have eq16067 (X0 X1 X2 X4 X5 X6 X7 X8 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X1 ((X2 ◇ X0) ◇ (((((finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2)) ◇ X6) ◇ ((finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2)) ◇ X6)) ◇ (X8 ◇ ((X8 ◇ X8) ◇ ((finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2)) ◇ X6)))) ◇ (X0 ◇ X8)))) ◇ sK0) ◇ sK2) ◇ (((finv2 X1 ((X2 ◇ X0) ◇ (((((finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2)) ◇ X6) ◇ ((finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2)) ◇ X6)) ◇ (X8 ◇ ((X8 ◇ X8) ◇ ((finv1 X4 X5 (finv3 ((X4 ◇ X4) ◇ X5) X6) (finv2 X7 X2)) ◇ X6)))) ◇ (X0 ◇ X8)))) ◇ sK1) ◇ sK2))) := superpose eq7050 eq16034 -- forward demodulation 16034,7050
  have eq16089 (X0 X1 X2 X7 X8 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X1 ((X2 ◇ X0) ◇ ((((finv2 X7 X2) ◇ (finv2 X7 X2)) ◇ (X8 ◇ ((X8 ◇ X8) ◇ (finv2 X7 X2)))) ◇ (X0 ◇ X8)))) ◇ sK0) ◇ sK2) ◇ (((finv2 X1 ((X2 ◇ X0) ◇ ((((finv2 X7 X2) ◇ (finv2 X7 X2)) ◇ (X8 ◇ ((X8 ◇ X8) ◇ (finv2 X7 X2)))) ◇ (X0 ◇ X8)))) ◇ sK1) ◇ sK2))) := superpose eq25 eq16067 -- forward demodulation 16067,25
  have eq16100 (X0 X1 X2 X7 X8 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X1 ((X2 ◇ X0) ◇ ((((finv2 X7 X2) ◇ (finv2 X7 X2)) ◇ (X8 ◇ X2)) ◇ (X0 ◇ X8)))) ◇ sK0) ◇ sK2) ◇ (((finv2 X1 ((X2 ◇ X0) ◇ ((((finv2 X7 X2) ◇ (finv2 X7 X2)) ◇ (X8 ◇ X2)) ◇ (X0 ◇ X8)))) ◇ sK1) ◇ sK2))) := superpose eq8286 eq16089 -- forward demodulation 16089,8286
  have eq16109 (X0 X1 X2 X8 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X1 ((X2 ◇ X0) ◇ ((X2 ◇ X8) ◇ (X0 ◇ X8)))) ◇ sK0) ◇ sK2) ◇ (((finv2 X1 ((X2 ◇ X0) ◇ ((X2 ◇ X8) ◇ (X0 ◇ X8)))) ◇ sK1) ◇ sK2))) := superpose eq6632 eq16100 -- forward demodulation 16100,6632
  have eq16459 (X0 X1 X2 X3 : G) : (finv3 X1 ((X2 ◇ X2) ◇ (X2 ◇ X2))) = ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((finv3 X3 X3) ◇ X1)) ◇ (X2 ◇ X2)) := superpose eq5194 eq253 -- superposition 253,5194
  have eq16661 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ (X0 ◇ X0)) ◇ ((finv3 X3 X3) ◇ X1)) ◇ (X2 ◇ X2)) = X1 := superpose eq6121 eq16459 -- forward demodulation 16459,6121
  have eq17077 (X0 X1 X2 X3 : G) : ((finv1 (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2) (X1 ◇ X1) (finv3 X2 X2) X3) ◇ (X0 ◇ X0)) = X3 := superpose eq6046 eq274 -- superposition 274,6046
  have eq17133 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((finv3 X2 X2) ◇ (X3 ◇ (X1 ◇ X1)))) ◇ (X0 ◇ X0)) = X3 := superpose eq2068 eq17077 -- forward demodulation 17077,2068
  have eq17173 (X1 X3 : G) : (X3 ◇ (X1 ◇ X1)) = X3 := superpose eq16661 eq17133 -- forward demodulation 17133,16661
  have eq18036 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X1 ((X2 ◇ (X3 ◇ X3)) ◇ ((X2 ◇ (finv2 X4 X0)) ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((finv2 X1 ((X2 ◇ (X3 ◇ X3)) ◇ ((X2 ◇ (finv2 X4 X0)) ◇ X0))) ◇ sK1) ◇ sK2))) := superpose eq8286 eq16109 -- superposition 16109,8286
  have eq18089 (X0 X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X1 (X2 ◇ ((X2 ◇ (finv2 X4 X0)) ◇ X0))) ◇ sK0) ◇ sK2) ◇ (((finv2 X1 (X2 ◇ ((X2 ◇ (finv2 X4 X0)) ◇ X0))) ◇ sK1) ◇ sK2))) := superpose eq17173 eq18036 -- forward demodulation 18036,17173
  have eq18575 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X1 ((finv2 X2 X3) ◇ ((X0 ◇ X0) ◇ X3))) ◇ sK0) ◇ sK2) ◇ (((finv2 X1 ((finv2 X2 X3) ◇ ((X0 ◇ X0) ◇ X3))) ◇ sK1) ◇ sK2))) := superpose eq6046 eq18089 -- superposition 18089,6046
  have eq18647 (X0 X1 X2 X3 X4 : G) : ((((X0 ◇ X0) ◇ ((finv3 (finv3 X2 X2) X3) ◇ X4)) ◇ X3) ◇ (X1 ◇ X1)) = X4 := superpose eq6046 eq353 -- superposition 353,6046
  have eq18681 (X0 X1 X2 X3 X4 : G) : (finv1 X1 (finv2 X1 X2) X2 X0) = ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((finv3 (finv3 X3 X3) X4) ◇ X0)) ◇ X4) := superpose eq353 eq31 -- superposition 31,353
  have eq18698 (X0 X1 X2 X3 X4 X5 : G) : (finv1 X1 (finv2 X1 (X2 ◇ X2)) (finv2 X2 (X3 ◇ X3)) X0) = ((((X3 ◇ X3) ◇ (X3 ◇ X3)) ◇ ((finv3 (finv3 X4 X4) X5) ◇ X0)) ◇ X5) := superpose eq353 eq63 -- superposition 63,353
  have eq18725 (X0 X1 X2 X3 X4 X5 : G) : (finv1 X1 (finv2 X1 (X2 ◇ X2)) (finv2 X2 (X3 ◇ X3)) X0) = (((X3 ◇ X3) ◇ ((finv3 (finv3 X4 X4) X5) ◇ X0)) ◇ X5) := superpose eq17173 eq18698 -- forward demodulation 18698,17173
  have eq18737 (X0 X1 X2 X3 X4 : G) : (finv1 X1 (finv2 X1 X2) X2 X0) = (((X2 ◇ X2) ◇ ((finv3 (finv3 X3 X3) X4) ◇ X0)) ◇ X4) := superpose eq17173 eq18681 -- forward demodulation 18681,17173
  have eq18762 (X0 X2 X3 X4 : G) : (((X0 ◇ X0) ◇ ((finv3 (finv3 X2 X2) X3) ◇ X4)) ◇ X3) = X4 := superpose eq17173 eq18647 -- forward demodulation 18647,17173
  have eq18776 (X0 X1 X2 X3 X4 X5 : G) : (((finv2 X1 (X2 ◇ X2)) ◇ (finv2 X1 (X2 ◇ X2))) ◇ ((finv2 X2 (X3 ◇ X3)) ◇ (X0 ◇ (finv2 X1 (X2 ◇ X2))))) = (((X3 ◇ X3) ◇ ((finv3 (finv3 X4 X4) X5) ◇ X0)) ◇ X5) := superpose eq2068 eq18725 -- forward demodulation 18725,2068
  have eq18783 (X0 X1 X2 X3 X4 : G) : (((finv2 X1 X2) ◇ (finv2 X1 X2)) ◇ (X2 ◇ (X0 ◇ (finv2 X1 X2)))) = (((X2 ◇ X2) ◇ ((finv3 (finv3 X3 X3) X4) ◇ X0)) ◇ X4) := superpose eq2068 eq18737 -- forward demodulation 18737,2068
  have eq18803 (X0 X1 X2 X3 : G) : (((finv2 X1 (X2 ◇ X2)) ◇ (finv2 X1 (X2 ◇ X2))) ◇ ((finv2 X2 (X3 ◇ X3)) ◇ (X0 ◇ (finv2 X1 (X2 ◇ X2))))) = X0 := superpose eq18762 eq18776 -- forward demodulation 18776,18762
  have eq18809 (X0 X1 X2 : G) : (((finv2 X1 X2) ◇ (finv2 X1 X2)) ◇ (X2 ◇ (X0 ◇ (finv2 X1 X2)))) = X0 := superpose eq18762 eq18783 -- forward demodulation 18783,18762
  have eq18817 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((finv2 X2 (X3 ◇ X3)) ◇ (X0 ◇ (X1 ◇ X1)))) = X0 := superpose eq6233 eq18803 -- forward demodulation 18803,6233
  have eq18822 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((finv2 X2 (X3 ◇ X3)) ◇ X0)) = X0 := superpose eq17173 eq18817 -- forward demodulation 18817,17173
  have eq18824 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq6233 eq18822 -- forward demodulation 18822,6233
  have eq18826 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq17173 eq18824 -- forward demodulation 18824,17173
  have eq19373 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ (((X5 ◇ X5) ◇ X3) ◇ (X4 ◇ X4))) ◇ X3) = (finv2 X4 (((((finv2 X0 X1) ◇ (finv2 X0 X1)) ◇ X2) ◇ (X1 ◇ (X3 ◇ X3))) ◇ (finv2 X0 X1))) := superpose eq436 eq432 -- superposition 432,436
  have eq19394 (X0 X1 X2 X3 X4 : G) : (((((finv2 X0 X1) ◇ (finv2 X0 X1)) ◇ ((X2 ◇ X2) ◇ X3)) ◇ (X1 ◇ (X4 ◇ X4))) ◇ (finv2 X0 X1)) = X3 := superpose eq436 eq8287 -- superposition 8287,436
  have eq19555 (X0 X1 X2 X3 : G) : (((((finv2 X0 X1) ◇ (finv2 X0 X1)) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X1) ◇ (finv2 X0 X1)) = X3 := superpose eq17173 eq19394 -- forward demodulation 19394,17173
  have eq19569 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ (((X5 ◇ X5) ◇ X3) ◇ (X4 ◇ X4))) ◇ X3) = (finv2 X4 (((((finv2 X0 X1) ◇ (finv2 X0 X1)) ◇ X2) ◇ X1) ◇ (finv2 X0 X1))) := superpose eq17173 eq19373 -- forward demodulation 19373,17173
  have eq19619 (X0 X1 X3 : G) : ((X3 ◇ X1) ◇ (finv2 X0 X1)) = X3 := superpose eq18826 eq19555 -- forward demodulation 19555,18826
  have eq19621 (X0 X1 X2 X3 X4 X5 : G) : (finv2 X4 (((((finv2 X0 X1) ◇ (finv2 X0 X1)) ◇ X2) ◇ X1) ◇ (finv2 X0 X1))) = ((X2 ◇ ((X5 ◇ X5) ◇ X3)) ◇ X3) := superpose eq17173 eq19569 -- forward demodulation 19569,17173
  have eq19639 (X0 X1 X2 X3 X4 X5 : G) : ((X2 ◇ ((X5 ◇ X5) ◇ X3)) ◇ X3) = (finv2 X4 (((finv2 X0 X1) ◇ (finv2 X0 X1)) ◇ X2)) := superpose eq19619 eq19621 -- forward demodulation 19621,19619
  have eq19646 (X2 X3 X5 : G) : ((X2 ◇ ((X5 ◇ X5) ◇ X3)) ◇ X3) = X2 := superpose eq8287 eq19639 -- forward demodulation 19639,8287
  have eq19687 (X0 X1 X2 X3 : G) : (finv1 ((X1 ◇ X1) ◇ (X1 ◇ X1)) ((finv3 X0 X0) ◇ (X2 ◇ X2)) (X1 ◇ X1) (X3 ◇ (finv2 X2 ((X1 ◇ X1) ◇ (X1 ◇ X1))))) = X3 := superpose eq45 eq468 -- superposition 468,45
  have eq19828 (X0 X1 X2 X3 : G) : ((((finv3 X0 X0) ◇ (X2 ◇ X2)) ◇ ((finv3 X0 X0) ◇ (X2 ◇ X2))) ◇ ((X1 ◇ X1) ◇ ((X3 ◇ (finv2 X2 ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ ((finv3 X0 X0) ◇ (X2 ◇ X2))))) = X3 := superpose eq2068 eq19687 -- forward demodulation 19687,2068
  have eq19843 (X0 X1 X2 X3 : G) : ((X3 ◇ (finv2 X2 ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ ((finv3 X0 X0) ◇ (X2 ◇ X2))) = X3 := superpose eq18826 eq19828 -- forward demodulation 19828,18826
  have eq19855 (X0 X1 X2 X3 : G) : ((X3 ◇ (finv2 X2 ((X1 ◇ X1) ◇ (X1 ◇ X1)))) ◇ (finv3 X0 X0)) = X3 := superpose eq17173 eq19843 -- forward demodulation 19843,17173
  have eq19866 (X0 X1 X3 : G) : ((X3 ◇ (X1 ◇ X1)) ◇ (finv3 X0 X0)) = X3 := superpose eq8287 eq19855 -- forward demodulation 19855,8287
  have eq19873 (X0 X3 : G) : (X3 ◇ (finv3 X0 X0)) = X3 := superpose eq17173 eq19866 -- forward demodulation 19866,17173
  have eq22345 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X3 ((finv2 X4 ((X2 ◇ (X1 ◇ (X5 ◇ X5))) ◇ (finv2 X0 X1))) ◇ (finv2 (finv2 X0 X1) X2))) ◇ sK0) ◇ sK2) ◇ (((finv2 X3 ((finv2 X4 ((X2 ◇ (X1 ◇ (X5 ◇ X5))) ◇ (finv2 X0 X1))) ◇ (finv2 (finv2 X0 X1) X2))) ◇ sK1) ◇ sK2))) := superpose eq1485 eq18575 -- superposition 18575,1485
  have eq22366 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X3 ((finv2 X4 ((X2 ◇ X1) ◇ (finv2 X0 X1))) ◇ (finv2 (finv2 X0 X1) X2))) ◇ sK0) ◇ sK2) ◇ (((finv2 X3 ((finv2 X4 ((X2 ◇ X1) ◇ (finv2 X0 X1))) ◇ (finv2 (finv2 X0 X1) X2))) ◇ sK1) ◇ sK2))) := superpose eq17173 eq22345 -- forward demodulation 22345,17173
  have eq22390 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X3 ((finv2 X4 X2) ◇ (finv2 (finv2 X0 X1) X2))) ◇ sK0) ◇ sK2) ◇ (((finv2 X3 ((finv2 X4 X2) ◇ (finv2 (finv2 X0 X1) X2))) ◇ sK1) ◇ sK2))) := superpose eq19619 eq22366 -- forward demodulation 22366,19619
  have eq24222 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((finv2 X2 ((finv2 X3 X1) ◇ (finv2 X0 X1))) ◇ sK0) ◇ sK2) ◇ (((finv2 X2 ((finv2 X3 X1) ◇ (finv2 X0 X1))) ◇ sK1) ◇ sK2))) := superpose eq9577 eq22390 -- superposition 22390,9577
  have eq24658 (X0 X1 X2 X3 X4 X5 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ X0) ◇ ((finv2 X1 X2) ◇ (finv2 X3 X2))) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ X5))) ◇ X0) ◇ sK0) ◇ sK2) ◇ ((((((X0 ◇ X0) ◇ ((finv2 X1 X2) ◇ (finv2 X3 X2))) ◇ (((X4 ◇ X4) ◇ X0) ◇ (X5 ◇ X5))) ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq46 eq24222 -- superposition 24222,46
  have eq24669 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ X0) ◇ ((finv2 X1 X2) ◇ (finv2 X3 X2))) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X0) ◇ sK0) ◇ sK2) ◇ ((((((X0 ◇ X0) ◇ ((finv2 X1 X2) ◇ (finv2 X3 X2))) ◇ ((X4 ◇ X4) ◇ X0)) ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq17173 eq24658 -- forward demodulation 24658,17173
  have eq24701 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ ((finv2 X1 X2) ◇ (finv2 X3 X2))) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ ((finv2 X1 X2) ◇ (finv2 X3 X2))) ◇ sK1) ◇ sK2))) := superpose eq19646 eq24669 -- forward demodulation 24669,19646
  have eq24755 (X0 X1 X2 X3 X4 : G) : (finv2 X1 (finv2 X2 X0)) = ((X0 ◇ ((finv3 X4 X4) ◇ (X1 ◇ X1))) ◇ (X3 ◇ X3)) := superpose eq8286 eq437 -- superposition 437,8286
  have eq25174 (X0 X1 X2 X4 : G) : (finv2 X1 (finv2 X2 X0)) = (X0 ◇ ((finv3 X4 X4) ◇ (X1 ◇ X1))) := superpose eq17173 eq24755 -- forward demodulation 24755,17173
  have eq25301 (X0 X1 X2 X4 : G) : (finv2 X1 (finv2 X2 X0)) = (X0 ◇ (finv3 X4 X4)) := superpose eq17173 eq25174 -- forward demodulation 25174,17173
  have eq25422 (X0 X1 X2 : G) : (finv2 X1 (finv2 X2 X0)) = X0 := superpose eq19873 eq25301 -- forward demodulation 25301,19873
  have eq25654 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((finv2 X4 (X4 ◇ X4)) ◇ (finv1 X2 (X2 ◇ X2) (finv2 (X2 ◇ X2) X3) X0))) ◇ (X1 ◇ X1)) = X3 := superpose eq24 eq472 -- superposition 472,24
  have eq25851 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((finv2 X4 (X4 ◇ X4)) ◇ (finv1 X2 (X2 ◇ X2) (finv2 (X2 ◇ X2) X3) X0))) = X3 := superpose eq17173 eq25654 -- forward demodulation 25654,17173
  have eq25952 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((finv2 X4 (X4 ◇ X4)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((finv2 (X2 ◇ X2) X3) ◇ (X0 ◇ (X2 ◇ X2)))))) = X3 := superpose eq2068 eq25851 -- forward demodulation 25851,2068
  have eq26033 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((finv2 X4 (X4 ◇ X4)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((finv2 (X2 ◇ X2) X3) ◇ X0)))) = X3 := superpose eq17173 eq25952 -- forward demodulation 25952,17173
  have eq26081 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((finv2 X4 (X4 ◇ X4)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (((X3 ◇ X3) ◇ ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3))) ◇ X0)))) = X3 := superpose eq4033 eq26033 -- forward demodulation 26033,4033
  have eq26112 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((finv2 X4 (X4 ◇ X4)) ◇ (((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X3) ◇ X0)))) = X3 := superpose eq18826 eq26081 -- forward demodulation 26081,18826
  have eq26124 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((finv2 X4 (X4 ◇ X4)) ◇ ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)))) = X3 := superpose eq17173 eq26112 -- forward demodulation 26112,17173
  have eq26131 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((X4 ◇ X4) ◇ ((X2 ◇ X2) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)))) = X3 := superpose eq6233 eq26124 -- forward demodulation 26124,6233
  have eq26135 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) = X3 := superpose eq18826 eq26131 -- forward demodulation 26131,18826
  have eq26136 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X2) ◇ X3) ◇ X0)) = X3 := superpose eq17173 eq26135 -- forward demodulation 26135,17173
  have eq29513 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((finv2 (X1 ◇ X1) sK1) ◇ (finv2 X2 sK1))) ◇ sK0) ◇ sK2) ◇ ((finv1 X0 (finv2 X0 X1) X1 (finv2 X2 sK1)) ◇ sK2))) := superpose eq594 eq24701 -- superposition 24701,594
  have eq29514 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((finv2 (X1 ◇ X1) sK1) ◇ (finv2 X2 sK1))) ◇ sK0) ◇ sK2) ◇ ((((finv2 X0 X1) ◇ (finv2 X0 X1)) ◇ (X1 ◇ ((finv2 X2 sK1) ◇ (finv2 X0 X1)))) ◇ sK2))) := superpose eq2068 eq29513 -- forward demodulation 29513,2068
  have eq29549 (X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((finv2 (X1 ◇ X1) sK1) ◇ (finv2 X2 sK1))) ◇ sK0) ◇ sK2) ◇ ((finv2 X2 sK1) ◇ sK2))) := superpose eq18809 eq29514 -- forward demodulation 29514,18809
  have eq29573 (X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (((sK1 ◇ sK1) ◇ ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ sK1))) ◇ (finv2 X2 sK1))) ◇ sK0) ◇ sK2) ◇ ((finv2 X2 sK1) ◇ sK2))) := superpose eq4033 eq29549 -- forward demodulation 29549,4033
  have eq29590 (X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))) ◇ sK0) ◇ sK2) ◇ ((finv2 X2 sK1) ◇ sK2))) := superpose eq11372 eq29573 -- forward demodulation 29573,11372
  have eq29598 (X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ sK0) ◇ sK2) ◇ ((finv2 X2 sK1) ◇ sK2))) := superpose eq8445 eq29590 -- forward demodulation 29590,8445
  have eq29601 (X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ ((finv2 X2 sK1) ◇ sK2))) := superpose eq17173 eq29598 -- forward demodulation 29598,17173
  have eq30510 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ ((X0 ◇ ((sK1 ◇ (X1 ◇ X0)) ◇ (finv2 X2 X1))) ◇ sK2))) := superpose eq1485 eq29601 -- superposition 29601,1485
  have eq34285 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((finv2 X2 X3) ◇ ((sK1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (finv2 X4 (finv2 X2 X3)))) ◇ sK2))) := superpose eq4792 eq30510 -- superposition 30510,4792
  have eq34321 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((finv2 X2 X3) ◇ ((sK1 ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ X3)) ◇ sK2))) := superpose eq25422 eq34285 -- forward demodulation 34285,25422
  have eq34384 (X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((finv2 X2 X3) ◇ (sK1 ◇ X3)) ◇ sK2))) := superpose eq8445 eq34321 -- forward demodulation 34321,8445
  have eq35531 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((X1 ◇ X1) ◇ sK0) ◇ sK2) ◇ (((finv2 X2 (finv3 sK1 X0)) ◇ X0) ◇ sK2))) := superpose eq17 eq34384 -- superposition 34384,17
  have eq35805 (X0 X1 X2 X3 X4 : G) : sK0 ≠ (sK1 ◇ ((((X4 ◇ X4) ◇ sK0) ◇ sK2) ◇ ((((((X0 ◇ X0) ◇ (finv3 sK1 X1)) ◇ (((X2 ◇ X2) ◇ X0) ◇ (X3 ◇ X3))) ◇ X0) ◇ X1) ◇ sK2))) := superpose eq46 eq35531 -- superposition 35531,46
  have eq35821 (X0 X1 X2 X4 : G) : sK0 ≠ (sK1 ◇ ((((X4 ◇ X4) ◇ sK0) ◇ sK2) ◇ ((((((X0 ◇ X0) ◇ (finv3 sK1 X1)) ◇ ((X2 ◇ X2) ◇ X0)) ◇ X0) ◇ X1) ◇ sK2))) := superpose eq17173 eq35805 -- forward demodulation 35805,17173
  have eq35832 (X0 X1 X4 : G) : sK0 ≠ (sK1 ◇ ((((X4 ◇ X4) ◇ sK0) ◇ sK2) ◇ ((((X0 ◇ X0) ◇ (finv3 sK1 X1)) ◇ X1) ◇ sK2))) := superpose eq19646 eq35821 -- forward demodulation 35821,19646
  have eq38126 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 sK1 (((X0 ◇ X0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK0) ◇ sK2)))) := superpose eq261 eq35832 -- superposition 35832,261
  have eq38127 (X0 X1 : G) : sK0 ≠ (((X0 ◇ X0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK0) ◇ sK2)) := superpose eq17 eq38126 -- forward demodulation 38126,17
  subsumption eq38127 eq26136

theorem Equation42323216_implies_Equation157258878 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation157258878 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation157258932_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation157258932 G) : Equation42323216 G := by
  have onto0 (w : G) : Function.Surjective (fun v => (v ◇ w)) := by
    intro t
    have inj : Function.Injective (fun x : G => ((((t ◇ t) ◇ (t ◇ x)) ◇ (((w ◇ w) ◇ w) ◇ t)) ◇ w)) := by
      intro a b hab
      exact (h a t t w).trans
        ((congrArg (fun hole : G => hole) hab).trans (h b t t w).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(((t ◇ t) ◇ (t ◇ a)) ◇ (((w ◇ w) ◇ w) ◇ t)), ha⟩
  let finv0 (w t : G) : G := Classical.choose (onto0 w t)
  have h0r (w a : G) : ((finv0 w a) ◇ w) = a := Classical.choose_spec (onto0 w a)
  have h0l (w a : G) : finv0 w (a ◇ w) = a :=
    Finite.injective_iff_surjective.mpr (onto0 w) (h0r w (a ◇ w))
  have onto1 (w z : G) : Function.Surjective (fun v => (v ◇ (((w ◇ w) ◇ w) ◇ z))) := by
    intro t
    have inj : Function.Injective (fun x : G => (((t ◇ t) ◇ (z ◇ x)) ◇ (((w ◇ w) ◇ w) ◇ z))) := by
      intro a b hab
      exact (h a t z w).trans
        ((congrArg (fun hole : G => (hole ◇ w)) hab).trans (h b t z w).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨((t ◇ t) ◇ (z ◇ a)), ha⟩
  let finv1 (w z t : G) : G := Classical.choose (onto1 w z t)
  have h1r (w z a : G) : ((finv1 w z a) ◇ (((w ◇ w) ◇ w) ◇ z)) = a := Classical.choose_spec (onto1 w z a)
  have h1l (w z a : G) : finv1 w z (a ◇ (((w ◇ w) ◇ w) ◇ z)) = a :=
    Finite.injective_iff_surjective.mpr (onto1 w z) (h1r w z (a ◇ (((w ◇ w) ◇ w) ◇ z)))
  have onto2 (y : G) : Function.Surjective (fun v => ((y ◇ y) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => ((y ◇ y) ◇ (t ◇ x))) := by
      intro a b hab
      exact (h a y t t).trans
        ((congrArg (fun hole : G => ((hole ◇ (((t ◇ t) ◇ t) ◇ t)) ◇ t)) hab).trans (h b y t t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(t ◇ a), ha⟩
  let finv2 (y t : G) : G := Classical.choose (onto2 y t)
  have h2r (y a : G) : ((y ◇ y) ◇ (finv2 y a)) = a := Classical.choose_spec (onto2 y a)
  have h2l (y a : G) : finv2 y ((y ◇ y) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto2 y) (h2r y ((y ◇ y) ◇ a))
  have onto3 (z : G) : Function.Surjective (fun v => (z ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => (z ◇ x)) := by
      intro a b hab
      exact (h a t z t).trans
        ((congrArg (fun hole : G => ((((t ◇ t) ◇ hole) ◇ (((t ◇ t) ◇ t) ◇ z)) ◇ t)) hab).trans (h b t z t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨a, ha⟩
  let finv3 (z t : G) : G := Classical.choose (onto3 z t)
  have h3r (z a : G) : (z ◇ (finv3 z a)) = a := Classical.choose_spec (onto3 z a)
  have h3l (z a : G) : finv3 z (z ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto3 z) (h3r z (z ◇ a))
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq14 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (((X3 ◇ X3) ◇ X3) ◇ X2)) ◇ X3) = X0 := mod_symm (h ..)
  have eq15 (X0 X1 : G) : ((finv0 X0 X1) ◇ X0) = X1 := mod_symm (h0r ..)
  have eq16 (X0 X1 : G) : (finv0 X0 (X1 ◇ X0)) = X1 := mod_symm (h0l ..)
  have eq17 (X0 X1 X2 : G) : ((finv1 X0 X1 X2) ◇ (((X0 ◇ X0) ◇ X0) ◇ X1)) = X2 := mod_symm (h1r ..)
  have eq18 (X0 X1 X2 : G) : (finv1 X0 X1 (X2 ◇ (((X0 ◇ X0) ◇ X0) ◇ X1))) = X2 := mod_symm (h1l ..)
  have eq19 (X0 X1 : G) : ((X0 ◇ X0) ◇ (finv2 X0 X1)) = X1 := mod_symm (h2r ..)
  have eq21 (X0 X1 : G) : (X0 ◇ (finv3 X0 X1)) = X1 := mod_symm (h3r ..)
  have eq22 (X0 X1 : G) : (finv3 X0 (X0 ◇ X1)) = X1 := mod_symm (h3l ..)
  have eq23 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq25 (X0 X1 : G) : (finv3 (finv0 X1 X0) X0) = X1 := superpose eq15 eq22 -- superposition 22,15
  have eq26 (X0 X1 : G) : (finv2 X1 X0) = (finv3 (X1 ◇ X1) X0) := superpose eq19 eq22 -- superposition 22,19
  have eq27 (X0 X1 : G) : (X1 ◇ X1) = (finv0 (finv2 X1 X0) X0) := superpose eq19 eq16 -- superposition 16,19
  have eq34 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X1) ◇ X2) = (finv3 (finv1 X1 X2 X0) X0) := superpose eq17 eq22 -- superposition 22,17
  have eq35 (X0 X1 X2 : G) : (finv1 X1 X2 X0) = (finv0 (((X1 ◇ X1) ◇ X1) ◇ X2) X0) := superpose eq17 eq16 -- superposition 16,17
  have eq52 (X0 X1 X2 : G) : (finv1 X0 ((X0 ◇ X0) ◇ X0) (X2 ◇ (finv0 (finv2 ((X0 ◇ X0) ◇ X0) X1) X1))) = X2 := superpose eq27 eq18 -- superposition 18,27
  have eq58 (X0 X1 X2 X3 : G) : (finv3 X2 X0) = ((((X1 ◇ X1) ◇ X0) ◇ (((X3 ◇ X3) ◇ X3) ◇ X2)) ◇ X3) := superpose eq21 eq14 -- superposition 14,21
  have eq60 (X0 X1 X2 X3 : G) : (finv2 X2 X0) = ((((X1 ◇ X1) ◇ X0) ◇ (((X3 ◇ X3) ◇ X3) ◇ (X2 ◇ X2))) ◇ X3) := superpose eq19 eq14 -- superposition 14,19
  have eq66 (X0 X1 X2 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X2)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) = X2 := superpose eq14 eq14 -- superposition 14,14
  have eq67 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ ((finv3 ((X2 ◇ X2) ◇ X2) X0) ◇ X3)) ◇ X0) ◇ X2) = X3 := superpose eq21 eq14 -- superposition 14,21
  have eq69 (X0 X1 : G) : (finv1 (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) X0 (X1 ◇ ((X0 ◇ X0) ◇ X0))) = X1 := superpose eq14 eq18 -- superposition 18,14
  have eq72 (X0 X1 X2 X3 : G) : (finv0 X1 X0) = (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (((X1 ◇ X1) ◇ X1) ◇ X3)) := superpose eq14 eq16 -- superposition 16,14
  have eq106 (X0 X1 X2 X3 X4 : G) : ((((X3 ◇ X3) ◇ (X1 ◇ X4)) ◇ (finv3 (finv1 X0 X1 X2) X2)) ◇ X0) = X4 := superpose eq34 eq14 -- superposition 14,34
  have eq107 (X0 X1 X2 X3 : G) : (finv1 X0 X1 (X3 ◇ (finv3 (finv1 X0 X1 X2) X2))) = X3 := superpose eq34 eq18 -- superposition 18,34
  have eq111 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (finv3 (finv1 sK1 sK2 X0) X0))) := superpose eq34 eq23 -- superposition 23,34
  have eq137 (X0 X1 X2 X3 : G) : (finv1 X0 X1 X3) = (finv0 (finv3 (finv1 X0 X1 X2) X2) X3) := superpose eq34 eq35 -- superposition 35,34
  have eq200 (X0 X1 X2 X3 : G) : (finv3 X1 (finv2 X2 X0)) = ((X0 ◇ (((X3 ◇ X3) ◇ X3) ◇ X1)) ◇ X3) := superpose eq19 eq58 -- superposition 58,19
  have eq205 (X0 X1 X2 X3 X4 : G) : (finv3 X1 X3) = ((((X4 ◇ X4) ◇ X3) ◇ (finv3 (finv1 X0 X1 X2) X2)) ◇ X0) := superpose eq34 eq58 -- superposition 58,34
  have eq207 (X0 X1 X2 : G) : (finv3 X0 X1) = ((((X2 ◇ X2) ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq14 eq58 -- superposition 58,14
  have eq208 (X0 X1 X2 X3 : G) : (finv3 (finv3 ((X1 ◇ X1) ◇ X1) X0) X2) = ((((X3 ◇ X3) ◇ X2) ◇ X0) ◇ X1) := superpose eq21 eq58 -- superposition 58,21
  have eq211 (X0 X1 X2 X3 : G) : (finv3 X2 ((((((X3 ◇ X3) ◇ X3) ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ X2)) ◇ (((X3 ◇ X3) ◇ X3) ◇ X2)) ◇ X0)) = ((finv3 X0 (X1 ◇ X1)) ◇ X3) := superpose eq58 eq58 -- superposition 58,58
  have eq212 (X0 X1 X2 : G) : (X0 ◇ X2) = (finv3 X1 ((((((X2 ◇ X2) ◇ X2) ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ X1)) ◇ (((X2 ◇ X2) ◇ X2) ◇ X1)) ◇ X0)) := superpose eq14 eq58 -- superposition 58,14
  have eq224 (X0 X1 X2 X3 : G) : (((X3 ◇ X3) ◇ X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ X0)) = (finv0 X2 (finv3 X0 X1)) := superpose eq58 eq16 -- superposition 16,58
  have eq235 (X0 X1 X3 : G) : ((finv3 X0 (X1 ◇ X1)) ◇ X3) = (X0 ◇ X3) := superpose eq212 eq211 -- forward demodulation 211,212
  have eq368 (X0 X1 X2 : G) : ((X0 ◇ (finv3 X0 (X1 ◇ X1))) ◇ (finv2 (finv3 X0 (X1 ◇ X1)) X2)) = X2 := superpose eq235 eq19 -- superposition 19,235
  have eq370 (X0 X1 X2 : G) : (finv2 (finv3 X0 (X1 ◇ X1)) X2) = (finv3 (X0 ◇ (finv3 X0 (X1 ◇ X1))) X2) := superpose eq235 eq26 -- superposition 26,235
  have eq374 (X0 X1 X2 X3 : G) : (finv1 (finv3 X0 (X1 ◇ X1)) X2 X3) = (finv0 (((X0 ◇ (finv3 X0 (X1 ◇ X1))) ◇ (finv3 X0 (X1 ◇ X1))) ◇ X2) X3) := superpose eq235 eq35 -- superposition 35,235
  have eq386 (X0 X1 X2 X3 : G) : (finv1 X1 X2 (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ X2))) = (finv3 X0 (X3 ◇ X3)) := superpose eq235 eq18 -- superposition 18,235
  have eq388 (X0 X3 : G) : (finv3 X0 (X3 ◇ X3)) = X0 := superpose eq18 eq386 -- forward demodulation 386,18
  have eq399 (X0 X1 X2 X3 : G) : (finv1 (finv3 X0 (X1 ◇ X1)) X2 X3) = (finv0 (((X1 ◇ X1) ◇ (finv3 X0 (X1 ◇ X1))) ◇ X2) X3) := superpose eq21 eq374 -- forward demodulation 374,21
  have eq403 (X0 X1 X2 : G) : (finv3 (X1 ◇ X1) X2) = (finv2 (finv3 X0 (X1 ◇ X1)) X2) := superpose eq21 eq370 -- forward demodulation 370,21
  have eq405 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (finv2 (finv3 X0 (X1 ◇ X1)) X2)) = X2 := superpose eq21 eq368 -- forward demodulation 368,21
  have eq416 (X0 X1 X2 X3 : G) : (finv1 X0 X2 X3) = (finv0 (((X1 ◇ X1) ◇ X0) ◇ X2) X3) := superpose eq388 eq399 -- forward demodulation 399,388
  have eq420 (X0 X1 X2 : G) : (finv2 X0 X2) = (finv3 (X1 ◇ X1) X2) := superpose eq388 eq403 -- forward demodulation 403,388
  have eq422 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (finv2 X0 X2)) = X2 := superpose eq388 eq405 -- forward demodulation 405,388
  have eq445 (X0 X1 X2 : G) : (finv0 X2 X1) = ((finv0 X0 X1) ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X0 ◇ X0) ◇ X0))) := superpose eq72 eq72 -- superposition 72,72
  have eq450 (X0 X1 X2 X3 : G) : (finv0 (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) X1) = (((X2 ◇ X2) ◇ (X3 ◇ X1)) ◇ ((finv0 X0 ((X0 ◇ X0) ◇ X0)) ◇ X3)) := superpose eq72 eq72 -- superposition 72,72
  have eq451 (X0 X1 X2 X3 X4 : G) : (finv0 X0 X3) = (((X4 ◇ X4) ◇ (X1 ◇ X3)) ◇ (finv3 (finv1 X0 X1 X2) X2)) := superpose eq34 eq72 -- superposition 72,34
  have eq453 (X0 X1 X2 : G) : (finv0 (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) X1) = (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq14 eq72 -- superposition 72,14
  have eq461 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ ((((X0 ◇ X0) ◇ X0) ◇ X3) ◇ X4)) ◇ (finv0 X0 X1)) ◇ (X3 ◇ X1)) = X4 := superpose eq72 eq14 -- superposition 14,72
  have eq465 (X0 X1 X2 X3 : G) : (finv1 (X2 ◇ X1) (((X0 ◇ X0) ◇ X0) ◇ X2) X3) = (finv0 (finv0 X0 X1) X3) := superpose eq72 eq35 -- superposition 35,72
  have eq474 (X0 X1 X2 : G) : (finv1 (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) X1 X2) = (finv0 ((finv0 X0 ((X0 ◇ X0) ◇ X0)) ◇ X1) X2) := superpose eq72 eq35 -- superposition 35,72
  have eq482 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X2 ◇ X1)) = (finv1 X0 X2 (finv0 X0 X1)) := superpose eq72 eq18 -- superposition 18,72
  have eq485 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X0) ◇ X3) = (finv3 ((X2 ◇ X2) ◇ (X3 ◇ X1)) (finv0 X0 X1)) := superpose eq72 eq22 -- superposition 22,72
  have eq494 (X0 X1 X2 : G) : (finv1 (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) X1 X2) = (finv0 ((X0 ◇ X0) ◇ X1) X2) := superpose eq16 eq474 -- forward demodulation 474,16
  have eq505 (X0 X1 X2 : G) : (finv1 X0 ((X0 ◇ X0) ◇ X0) X1) = (((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X0)) := superpose eq35 eq453 -- forward demodulation 453,35
  have eq507 (X0 X1 X2 X3 : G) : (finv0 (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) X1) = (((X2 ◇ X2) ◇ (X3 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X3)) := superpose eq16 eq450 -- forward demodulation 450,16
  have eq532 (X0 X1 X2 X3 : G) : (finv1 X0 ((X0 ◇ X0) ◇ X0) X1) = (((X2 ◇ X2) ◇ (X3 ◇ X1)) ◇ ((X0 ◇ X0) ◇ X3)) := superpose eq35 eq507 -- forward demodulation 507,35
  have eq555 (X0 X1 : G) : (finv0 X0 (X1 ◇ X1)) = X0 := superpose eq388 eq25 -- superposition 25,388
  have eq558 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (finv1 sK1 sK2 (X0 ◇ X0)))) := superpose eq388 eq111 -- superposition 111,388
  have eq564 (X0 X1 X2 X3 : G) : (finv2 X1 (finv2 X2 X0)) = ((X0 ◇ (((X3 ◇ X3) ◇ X3) ◇ (X1 ◇ X1))) ◇ X3) := superpose eq19 eq60 -- superposition 60,19
  have eq643 (X0 X1 X2 : G) : (finv1 (finv0 (finv2 ((X0 ◇ X0) ◇ X0) X1) X1) X0 (X2 ◇ ((X0 ◇ X0) ◇ X0))) = X2 := superpose eq27 eq69 -- superposition 69,27
  have eq995 (X0 : G) : (X0 ◇ X0) = (finv3 ((X0 ◇ X0) ◇ X0) ((X0 ◇ X0) ◇ X0)) := superpose eq66 eq58 -- superposition 58,66
  have eq1723 (X0 X1 X2 X3 : G) : (finv1 X0 X1 X3) = (finv0 (finv1 X0 X1 (X2 ◇ X2)) X3) := superpose eq388 eq137 -- superposition 137,388
  have eq2060 (X0 X1 X2 X3 X4 : G) : ((X3 ◇ X3) ◇ (finv3 (finv1 X0 X1 X2) X2)) = (finv1 X4 ((X0 ◇ X0) ◇ X0) (finv0 X4 X1)) := superpose eq34 eq482 -- superposition 482,34
  have eq2096 (X0 X1 X2 : G) : (finv0 X1 X2) = (finv1 X0 ((X1 ◇ X1) ◇ X1) (finv0 X0 X2)) := superpose eq482 eq72 -- superposition 72,482
  have eq2097 (X0 X1 X2 : G) : ((finv1 X0 ((X1 ◇ X1) ◇ X1) (finv0 X0 X2)) ◇ X1) = X2 := superpose eq482 eq14 -- superposition 14,482
  have eq2185 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (finv1 sK1 sK2 (finv1 X0 X1 (finv0 X0 X1))))) := superpose eq482 eq558 -- superposition 558,482
  have eq2270 (X0 X1 X2 X3 : G) : (finv0 X0 X1) = ((X3 ◇ X3) ◇ (finv3 (finv1 X0 X1 X2) X2)) := superpose eq2096 eq2060 -- forward demodulation 2060,2096
  have eq2292 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (finv1 sK1 sK2 ((X0 ◇ X0) ◇ (X1 ◇ X1))))) := superpose eq482 eq2185 -- superposition 2185,482
  have eq3104 (X0 X1 X2 X3 X4 : G) : ((finv1 X0 ((X1 ◇ X1) ◇ X1) (finv0 X0 X2)) ◇ X1) = (finv3 X2 (finv2 X3 (X4 ◇ X4))) := superpose eq482 eq200 -- superposition 200,482
  have eq3213 (X0 X1 X2 X3 X4 X5 : G) : (finv1 X3 X4 (finv3 X0 (finv2 X1 X2))) = (X2 ◇ ((((finv3 (finv1 X3 X4 X5) X5) ◇ (finv3 (finv1 X3 X4 X5) X5)) ◇ (finv3 (finv1 X3 X4 X5) X5)) ◇ X0)) := superpose eq200 eq107 -- superposition 107,200
  have eq3214 (X0 X1 X2 X3 X4 : G) : (finv1 X3 X4 (finv3 X0 (finv2 X1 X2))) = (X2 ◇ ((finv0 X3 X4) ◇ X0)) := superpose eq2270 eq3213 -- forward demodulation 3213,2270
  have eq3263 (X2 X3 X4 : G) : (finv3 X2 (finv2 X3 (X4 ◇ X4))) = X2 := superpose eq2097 eq3104 -- forward demodulation 3104,2097
  have eq3836 (X0 X1 X2 X3 : G) : (X0 ◇ X2) = (finv3 X1 ((((finv3 (finv1 X2 X1 X3) X3) ◇ (finv3 (finv1 X2 X1 X3) X3)) ◇ (finv3 (finv1 X2 X1 X3) X3)) ◇ X0)) := superpose eq14 eq205 -- superposition 205,14
  have eq3875 (X0 X1 X2 : G) : (X0 ◇ X2) = (finv3 X1 ((finv0 X2 X1) ◇ X0)) := superpose eq2270 eq3836 -- forward demodulation 3836,2270
  have eq4215 (X0 X1 X2 X3 : G) : (finv0 X0 X1) = (finv3 (((finv3 (finv1 X0 X2 X3) X3) ◇ (finv3 (finv1 X0 X2 X3) X3)) ◇ (finv3 (finv1 X0 X2 X3) X3)) (X2 ◇ X1)) := superpose eq451 eq67 -- superposition 67,451
  have eq4245 (X0 X1 X2 : G) : (finv0 X0 X1) = (finv3 (finv0 X0 X2) (X2 ◇ X1)) := superpose eq2270 eq4215 -- forward demodulation 4215,2270
  have eq4437 (X0 X1 X2 X3 X4 : G) : (finv1 (X2 ◇ X3) (finv3 X0 (finv2 X1 ((((X2 ◇ X2) ◇ X2) ◇ X0) ◇ (((X2 ◇ X2) ◇ X2) ◇ X0)))) X4) = (finv0 (finv0 (((X2 ◇ X2) ◇ X2) ◇ X0) X3) X4) := superpose eq200 eq465 -- superposition 465,200
  have eq4502 (X0 X1 X2 X3 X4 : G) : (finv1 (X2 ◇ X3) (finv3 X0 (finv2 X1 ((((X2 ◇ X2) ◇ X2) ◇ X0) ◇ (((X2 ◇ X2) ◇ X2) ◇ X0)))) X4) = (finv0 (finv1 X2 X0 X3) X4) := superpose eq35 eq4437 -- forward demodulation 4437,35
  have eq4543 (X0 X2 X3 X4 : G) : (finv1 (X2 ◇ X3) X0 X4) = (finv0 (finv1 X2 X0 X3) X4) := superpose eq3263 eq4502 -- forward demodulation 4502,3263
  have eq5085 (X0 X1 X2 : G) : (finv3 (X0 ◇ X0) X1) = ((((X2 ◇ X2) ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) := superpose eq995 eq208 -- superposition 208,995
  have eq5167 (X0 X1 X2 : G) : (finv3 (finv1 (X1 ◇ X1) X0 X2) X2) = (finv3 (finv3 ((X0 ◇ X0) ◇ X0) (X1 ◇ X1)) (X1 ◇ X1)) := superpose eq208 eq34 -- superposition 34,208
  have eq5298 (X0 X1 X2 : G) : (finv3 ((X0 ◇ X0) ◇ X0) (X1 ◇ X1)) = (finv3 (finv1 (X1 ◇ X1) X0 X2) X2) := superpose eq388 eq5167 -- forward demodulation 5167,388
  have eq5340 (X0 X1 X2 : G) : (finv2 X0 X1) = ((((X2 ◇ X2) ◇ X1) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X0) := superpose eq26 eq5085 -- forward demodulation 5085,26
  have eq5373 (X0 X1 X2 : G) : (finv3 ((X0 ◇ X0) ◇ X0) (X1 ◇ X1)) = (finv3 (finv0 (finv1 X1 X0 X1) X2) X2) := superpose eq4543 eq5298 -- forward demodulation 5298,4543
  have eq5398 (X0 X1 : G) : (finv3 ((X0 ◇ X0) ◇ X0) (X1 ◇ X1)) = (finv1 X1 X0 X1) := superpose eq25 eq5373 -- forward demodulation 5373,25
  have eq5412 (X0 X1 : G) : ((X0 ◇ X0) ◇ X0) = (finv1 X1 X0 X1) := superpose eq388 eq5398 -- forward demodulation 5398,388
  have eq6350 (X0 X1 X2 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X2 ◇ X2) ◇ X2))) = (finv0 X1 (X0 ◇ X2)) := superpose eq16 eq445 -- superposition 445,16
  have eq6389 (X0 X1 X2 X3 : G) : (finv0 (((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X0) X3) = ((finv0 X2 X3) ◇ (finv3 X0 (finv2 X1 ((((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X0) ◇ (((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X0))))) := superpose eq200 eq445 -- superposition 445,200
  have eq6437 (X0 X2 X3 : G) : ((finv0 X2 X3) ◇ X0) = (finv0 (((((X2 ◇ X2) ◇ X2) ◇ ((X2 ◇ X2) ◇ X2)) ◇ ((X2 ◇ X2) ◇ X2)) ◇ X0) X3) := superpose eq3263 eq6389 -- forward demodulation 6389,3263
  have eq6473 (X0 X2 X3 : G) : ((finv0 X2 X3) ◇ X0) = (finv1 ((X2 ◇ X2) ◇ X2) X0 X3) := superpose eq35 eq6437 -- forward demodulation 6437,35
  have eq6488 (X0 X2 X3 : G) : ((finv0 X2 X3) ◇ X0) = (finv0 (finv1 (X2 ◇ X2) X0 X2) X3) := superpose eq4543 eq6473 -- forward demodulation 6473,4543
  have eq6495 (X0 X2 X3 : G) : ((finv0 X2 X3) ◇ X0) = (finv0 (finv0 (finv1 X2 X0 X2) X2) X3) := superpose eq4543 eq6488 -- forward demodulation 6488,4543
  have eq7059 (X0 X1 X2 X3 : G) : ((((finv2 X0 X1) ◇ (finv2 X0 X1)) ◇ (finv2 X0 X1)) ◇ X2) = (finv3 ((X3 ◇ X3) ◇ (X2 ◇ X1)) (X0 ◇ X0)) := superpose eq27 eq485 -- superposition 485,27
  have eq7337 (X0 X1 X2 X3 : G) : ((X3 ◇ X3) ◇ (X2 ◇ X1)) = ((((finv2 X0 X1) ◇ (finv2 X0 X1)) ◇ (finv2 X0 X1)) ◇ X2) := superpose eq388 eq7059 -- forward demodulation 7059,388
  have eq7434 (X1 X2 X3 : G) : (X1 ◇ X2) = ((X3 ◇ X3) ◇ (X2 ◇ X1)) := superpose eq422 eq7337 -- forward demodulation 7337,422
  have eq7696 (X0 X1 X2 X3 X4 : G) : ((finv1 X0 ((X1 ◇ X1) ◇ X1) (finv0 X0 (X2 ◇ X2))) ◇ X1) = (finv2 X2 (finv2 X3 (X4 ◇ X4))) := superpose eq482 eq564 -- superposition 564,482
  have eq7814 (X0 X1 X2 X3 : G) : (finv1 (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0)) X2 (X3 ◇ (finv2 X0 (finv2 X1 ((((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0))))))) = X3 := superpose eq564 eq18 -- superposition 18,564
  have eq7925 (X0 X1 X2 X3 : G) : (finv0 (finv1 ((X2 ◇ X2) ◇ X2) X2 (X0 ◇ X0)) (X3 ◇ (finv2 X0 (finv2 X1 ((((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0))))))) = X3 := superpose eq4543 eq7814 -- forward demodulation 7814,4543
  have eq8027 (X2 X3 X4 : G) : (X2 ◇ X2) = (finv2 X2 (finv2 X3 (X4 ◇ X4))) := superpose eq2097 eq7696 -- forward demodulation 7696,2097
  have eq8082 (X0 X1 X2 X3 : G) : (finv1 ((X2 ◇ X2) ◇ X2) X2 (X3 ◇ (finv2 X0 (finv2 X1 ((((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0))))))) = X3 := superpose eq1723 eq7925 -- forward demodulation 7925,1723
  have eq8160 (X0 X1 X2 X3 : G) : (finv0 (finv1 (X2 ◇ X2) X2 X2) (X3 ◇ (finv2 X0 (finv2 X1 ((((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ X0))))))) = X3 := superpose eq4543 eq8082 -- forward demodulation 8082,4543
  have eq8197 (X0 X2 X3 : G) : (finv0 (finv1 (X2 ◇ X2) X2 X2) (X3 ◇ (X0 ◇ X0))) = X3 := superpose eq8027 eq8160 -- forward demodulation 8160,8027
  have eq8219 (X0 X2 X3 : G) : (finv0 (finv0 (finv1 X2 X2 X2) X2) (X3 ◇ (X0 ◇ X0))) = X3 := superpose eq4543 eq8197 -- forward demodulation 8197,4543
  have eq8236 (X0 X2 X3 : G) : ((finv0 X2 (X3 ◇ (X0 ◇ X0))) ◇ X2) = X3 := superpose eq6495 eq8219 -- forward demodulation 8219,6495
  have eq8250 (X0 X3 : G) : (X3 ◇ (X0 ◇ X0)) = X3 := superpose eq15 eq8236 -- forward demodulation 8236,15
  have eq8340 (X0 X1 X2 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1))) = (X0 ◇ (finv0 (finv2 ((X1 ◇ X1) ◇ X1) X2) X2)) := superpose eq52 eq17 -- superposition 17,52
  have eq8377 (X0 X1 X2 : G) : (finv0 X1 (X0 ◇ X1)) = (X0 ◇ (finv0 (finv2 ((X1 ◇ X1) ◇ X1) X2) X2)) := superpose eq6350 eq8340 -- forward demodulation 8340,6350
  have eq8423 (X0 X1 X2 : G) : (X0 ◇ (finv0 (finv2 ((X1 ◇ X1) ◇ X1) X2) X2)) = X0 := superpose eq16 eq8377 -- forward demodulation 8377,16
  have eq9540 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ (finv3 X0 (X0 ◇ ((X2 ◇ X2) ◇ X2)))) ◇ (finv0 (finv2 ((X2 ◇ X2) ◇ X2) X4) X4)) = X3 := superpose eq643 eq106 -- superposition 106,643
  have eq9547 (X0 X1 X2 X3 X4 : G) : (finv3 X1 X2) = ((((X3 ◇ X3) ◇ X2) ◇ (finv3 X0 (X0 ◇ ((X1 ◇ X1) ◇ X1)))) ◇ (finv0 (finv2 ((X1 ◇ X1) ◇ X1) X4) X4)) := superpose eq643 eq205 -- superposition 205,643
  have eq9555 (X0 X1 X2 X3 : G) : (finv3 X1 X2) = (((X3 ◇ X3) ◇ X2) ◇ (finv3 X0 (X0 ◇ ((X1 ◇ X1) ◇ X1)))) := superpose eq8423 eq9547 -- forward demodulation 9547,8423
  have eq9559 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ (finv3 X0 (X0 ◇ ((X2 ◇ X2) ◇ X2)))) = X3 := superpose eq8423 eq9540 -- forward demodulation 9540,8423
  have eq9573 (X1 X2 X3 : G) : (finv3 X1 X2) = (((X3 ◇ X3) ◇ X2) ◇ ((X1 ◇ X1) ◇ X1)) := superpose eq22 eq9555 -- forward demodulation 9555,22
  have eq9575 (X1 X2 X3 : G) : (((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ ((X2 ◇ X2) ◇ X2)) = X3 := superpose eq22 eq9559 -- forward demodulation 9559,22
  have eq9579 (X2 X3 : G) : (finv1 X2 ((X2 ◇ X2) ◇ X2) X3) = X3 := superpose eq532 eq9575 -- forward demodulation 9575,532
  have eq14355 (X0 X1 X2 : G) : (finv0 (X0 ◇ X1) X2) = ((finv0 X0 X2) ◇ (finv1 X0 ((X0 ◇ X0) ◇ X0) X1)) := superpose eq505 eq445 -- superposition 445,505
  have eq14453 (X0 X1 X2 : G) : (finv0 (X0 ◇ X1) X2) = ((finv0 X0 X2) ◇ X1) := superpose eq9579 eq14355 -- forward demodulation 14355,9579
  have eq14766 (X0 X1 X2 X3 : G) : (finv1 X1 ((X1 ◇ X1) ◇ X1) X2) = (((X3 ◇ X3) ◇ ((finv3 (X1 ◇ X1) X0) ◇ X2)) ◇ X0) := superpose eq21 eq532 -- superposition 532,21
  have eq15045 (X0 X1 X2 : G) : (finv1 X1 ((X1 ◇ X1) ◇ X1) X2) = ((X2 ◇ (finv3 (X1 ◇ X1) X0)) ◇ X0) := superpose eq7434 eq14766 -- forward demodulation 14766,7434
  have eq15077 (X0 X1 X2 : G) : (finv1 X1 ((X1 ◇ X1) ◇ X1) X2) = ((X2 ◇ (finv2 X1 X0)) ◇ X0) := superpose eq26 eq15045 -- forward demodulation 15045,26
  have eq15096 (X0 X1 X2 : G) : ((X2 ◇ (finv2 X1 X0)) ◇ X0) = X2 := superpose eq9579 eq15077 -- forward demodulation 15077,9579
  have eq15689 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)) = (finv0 X1 (finv3 X2 (finv0 X0 X2))) := superpose eq461 eq224 -- superposition 224,461
  have eq15690 (X0 X1 X2 : G) : (finv3 X2 (finv0 X0 X2)) = ((((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X1) := superpose eq461 eq58 -- superposition 58,461
  have eq15726 (X0 X1 X2 : G) : (finv2 X1 X0) = (finv3 X2 (finv0 X0 X2)) := superpose eq5340 eq15690 -- forward demodulation 15690,5340
  have eq15727 (X0 X1 X2 : G) : (finv3 X1 X0) = (finv0 X1 (finv3 X2 (finv0 X0 X2))) := superpose eq9573 eq15689 -- forward demodulation 15689,9573
  have eq19964 (X0 X1 : G) : (finv3 X0 X0) = (finv1 X1 ((X0 ◇ X0) ◇ X0) (finv0 X1 ((X0 ◇ X0) ◇ X0))) := superpose eq207 eq482 -- superposition 482,207
  have eq20148 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (finv1 sK1 sK2 ((X1 ◇ X1) ◇ (finv3 X0 X0))))) := superpose eq207 eq2292 -- superposition 2292,207
  have eq20223 (X0 : G) : (finv0 X0 ((X0 ◇ X0) ◇ X0)) = (finv3 X0 X0) := superpose eq2096 eq19964 -- forward demodulation 19964,2096
  have eq20234 (X0 : G) : (X0 ◇ X0) = (finv3 X0 X0) := superpose eq16 eq20223 -- forward demodulation 20223,16
  have eq21279 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (finv1 sK1 sK2 (finv3 X0 (finv2 X1 ((((finv3 X2 X2) ◇ (finv3 X2 X2)) ◇ (finv3 X2 X2)) ◇ X0)))))) := superpose eq200 eq20148 -- superposition 20148,200
  have eq21283 (X0 X2 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((((finv3 X2 X2) ◇ (finv3 X2 X2)) ◇ (finv3 X2 X2)) ◇ X0) ◇ ((finv0 sK1 sK2) ◇ X0)))) := superpose eq3214 eq21279 -- forward demodulation 21279,3214
  have eq21297 (X0 X2 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ (X2 ◇ X2)) ◇ X0) ◇ ((finv0 sK1 sK2) ◇ X0)))) := superpose eq20234 eq21283 -- forward demodulation 21283,20234
  have eq21304 (X0 X2 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ ((((X2 ◇ X2) ◇ (X2 ◇ X2)) ◇ X0) ◇ ((finv0 sK1 sK2) ◇ X0)))) := superpose eq8250 eq21297 -- forward demodulation 21297,8250
  have eq21308 (X0 X2 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((X2 ◇ X2) ◇ X0) ◇ ((finv0 sK1 sK2) ◇ X0)))) := superpose eq8250 eq21304 -- forward demodulation 21304,8250
  have eq23981 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ (finv3 (finv0 sK1 sK2) X0)) ◇ X0))) := superpose eq21 eq21308 -- superposition 21308,21
  have eq26141 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (finv3 ((X0 ◇ X0) ◇ (X1 ◇ X2)) (finv0 (finv3 (finv0 sK1 sK2) X1) X2)))) := superpose eq485 eq23981 -- superposition 23981,485
  have eq26153 (X1 X2 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (finv3 (X2 ◇ X1) (finv0 (finv3 (finv0 sK1 sK2) X1) X2)))) := superpose eq7434 eq26141 -- forward demodulation 26141,7434
  have eq29385 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (finv3 X0 (finv0 (finv3 (finv0 sK1 sK2) (finv2 X1 X0)) (X1 ◇ X1))))) := superpose eq19 eq26153 -- superposition 26153,19
  have eq29407 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (finv3 X0 (finv3 (finv0 sK1 sK2) (finv2 X1 X0))))) := superpose eq555 eq29385 -- forward demodulation 29385,555
  have eq32270 (X0 : G) : sK0 ≠ (sK1 ◇ (finv3 (finv0 sK1 sK2) (finv2 X0 (((sK1 ◇ sK1) ◇ sK0) ◇ sK2)))) := superpose eq21 eq29407 -- superposition 29407,21
  have eq34781 (X0 : G) : sK0 ≠ (sK1 ◇ (finv3 (finv0 sK1 sK2) (finv3 X0 (finv0 (((sK1 ◇ sK1) ◇ sK0) ◇ sK2) X0)))) := superpose eq15726 eq32270 -- superposition 32270,15726
  have eq34879 (X0 : G) : sK0 ≠ (sK1 ◇ (finv3 (finv0 sK1 sK2) (finv3 X0 (finv1 sK0 sK2 X0)))) := superpose eq416 eq34781 -- forward demodulation 34781,416
  have eq34900 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 (finv0 sK1 sK2) (finv2 X0 (finv1 sK0 sK2 (X1 ◇ X1))))) := superpose eq420 eq34879 -- superposition 34879,420
  have eq34989 (X0 : G) : sK0 ≠ (sK1 ◇ (finv3 (finv0 sK1 sK2) (finv2 X0 (((sK0 ◇ sK0) ◇ sK0) ◇ sK2)))) := superpose eq18 eq34900 -- superposition 34900,18
  have eq35181 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 (finv0 sK1 sK2) (finv2 X1 ((finv1 X0 sK0 X0) ◇ sK2)))) := superpose eq5412 eq34989 -- superposition 34989,5412
  have eq35205 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 (finv0 sK1 sK2) (finv3 X0 (finv0 ((finv1 X1 sK0 X1) ◇ sK2) X0)))) := superpose eq15726 eq35181 -- superposition 35181,15726
  have eq35211 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 (finv0 sK1 sK2) (finv3 X0 ((finv0 (finv1 X1 sK0 X1) X0) ◇ sK2)))) := superpose eq14453 eq35205 -- forward demodulation 35205,14453
  have eq35213 (X1 : G) : sK0 ≠ (sK1 ◇ (finv3 (finv0 sK1 sK2) (sK2 ◇ (finv1 X1 sK0 X1)))) := superpose eq3875 eq35211 -- forward demodulation 35211,3875
  have eq35215 (X1 : G) : sK0 ≠ (sK1 ◇ (finv0 sK1 (finv1 X1 sK0 X1))) := superpose eq4245 eq35213 -- forward demodulation 35213,4245
  have eq35239 (X0 : G) : sK0 ≠ (sK1 ◇ (finv0 sK1 (finv0 ((X0 ◇ X0) ◇ sK0) (((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0))))) := superpose eq494 eq35215 -- superposition 35215,494
  have eq35251 (X0 : G) : sK0 ≠ (sK1 ◇ (finv0 sK1 ((X0 ◇ X0) ◇ sK0))) := superpose eq555 eq35239 -- forward demodulation 35239,555
  have eq35358 (X0 : G) : sK0 ≠ (sK1 ◇ (finv0 sK1 (finv2 X0 sK0))) := superpose eq15096 eq35251 -- superposition 35251,15096
  have eq35413 (X0 : G) : sK0 ≠ (sK1 ◇ (finv0 sK1 (finv3 X0 (finv0 sK0 X0)))) := superpose eq15726 eq35358 -- superposition 35358,15726
  have eq35418 : sK0 ≠ (sK1 ◇ (finv3 sK1 sK0)) := superpose eq15727 eq35413 -- forward demodulation 35413,15727
  subsumption eq35418 eq21

theorem Equation42323216_implies_Equation157258932 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation157258932 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation163876110_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation163876110 G) : Equation42323216 G := by
  have onto0 (w : G) : Function.Surjective (fun v => (v ◇ w)) := by
    intro t
    have inj : Function.Injective (fun x : G => ((((t ◇ t) ◇ (((t ◇ w) ◇ w) ◇ x)) ◇ (w ◇ t)) ◇ w)) := by
      intro a b hab
      exact (h a t t w).trans
        ((congrArg (fun hole : G => hole) hab).trans (h b t t w).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(((t ◇ t) ◇ (((t ◇ w) ◇ w) ◇ a)) ◇ (w ◇ t)), ha⟩
  let finv0 (w t : G) : G := Classical.choose (onto0 w t)
  have h0r (w a : G) : ((finv0 w a) ◇ w) = a := Classical.choose_spec (onto0 w a)
  have h0l (w a : G) : finv0 w (a ◇ w) = a :=
    Finite.injective_iff_surjective.mpr (onto0 w) (h0r w (a ◇ w))
  have onto1 (w z : G) : Function.Surjective (fun v => (v ◇ (w ◇ z))) := by
    intro t
    have inj : Function.Injective (fun x : G => (((t ◇ t) ◇ (((z ◇ w) ◇ w) ◇ x)) ◇ (w ◇ z))) := by
      intro a b hab
      exact (h a t z w).trans
        ((congrArg (fun hole : G => (hole ◇ w)) hab).trans (h b t z w).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨((t ◇ t) ◇ (((z ◇ w) ◇ w) ◇ a)), ha⟩
  let finv1 (w z t : G) : G := Classical.choose (onto1 w z t)
  have h1r (w z a : G) : ((finv1 w z a) ◇ (w ◇ z)) = a := Classical.choose_spec (onto1 w z a)
  have h1l (w z a : G) : finv1 w z (a ◇ (w ◇ z)) = a :=
    Finite.injective_iff_surjective.mpr (onto1 w z) (h1r w z (a ◇ (w ◇ z)))
  have onto2 (y : G) : Function.Surjective (fun v => ((y ◇ y) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => ((y ◇ y) ◇ (((t ◇ t) ◇ t) ◇ x))) := by
      intro a b hab
      exact (h a y t t).trans
        ((congrArg (fun hole : G => ((hole ◇ (t ◇ t)) ◇ t)) hab).trans (h b y t t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(((t ◇ t) ◇ t) ◇ a), ha⟩
  let finv2 (y t : G) : G := Classical.choose (onto2 y t)
  have h2r (y a : G) : ((y ◇ y) ◇ (finv2 y a)) = a := Classical.choose_spec (onto2 y a)
  have h2l (y a : G) : finv2 y ((y ◇ y) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto2 y) (h2r y ((y ◇ y) ◇ a))
  have onto3 (z w : G) : Function.Surjective (fun v => (((z ◇ w) ◇ w) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => (((z ◇ w) ◇ w) ◇ x)) := by
      intro a b hab
      exact (h a t z w).trans
        ((congrArg (fun hole : G => ((((t ◇ t) ◇ hole) ◇ (w ◇ z)) ◇ w)) hab).trans (h b t z w).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨a, ha⟩
  let finv3 (z w t : G) : G := Classical.choose (onto3 z w t)
  have h3r (z w a : G) : (((z ◇ w) ◇ w) ◇ (finv3 z w a)) = a := Classical.choose_spec (onto3 z w a)
  have h3l (z w a : G) : finv3 z w (((z ◇ w) ◇ w) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto3 z w) (h3r z w (((z ◇ w) ◇ w) ◇ a))
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq14 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X3) ◇ X0)) ◇ (X3 ◇ X2)) ◇ X3) = X0 := mod_symm (h ..)
  have eq15 (X0 X1 : G) : ((finv0 X0 X1) ◇ X0) = X1 := mod_symm (h0r ..)
  have eq16 (X0 X1 : G) : (finv0 X0 (X1 ◇ X0)) = X1 := mod_symm (h0l ..)
  have eq17 (X0 X1 X2 : G) : ((finv1 X0 X1 X2) ◇ (X0 ◇ X1)) = X2 := mod_symm (h1r ..)
  have eq18 (X0 X1 X2 : G) : (finv1 X0 X1 (X2 ◇ (X0 ◇ X1))) = X2 := mod_symm (h1l ..)
  have eq19 (X0 X1 : G) : ((X0 ◇ X0) ◇ (finv2 X0 X1)) = X1 := mod_symm (h2r ..)
  have eq20 (X0 X1 : G) : (finv2 X0 ((X0 ◇ X0) ◇ X1)) = X1 := mod_symm (h2l ..)
  have eq21 (X0 X1 X2 : G) : (((X0 ◇ X1) ◇ X1) ◇ (finv3 X0 X1 X2)) = X2 := mod_symm (h3r ..)
  have eq22 (X0 X1 X2 : G) : (finv3 X0 X1 (((X0 ◇ X1) ◇ X1) ◇ X2)) = X2 := mod_symm (h3l ..)
  have eq23 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq24 (X0 X1 : G) : (X1 ◇ X1) = (finv0 (finv2 X1 X0) X0) := superpose eq19 eq16 -- superposition 16,19
  have eq25 (X0 X1 X2 : G) : ((finv1 (finv0 X1 X0) X1 X2) ◇ X0) = X2 := superpose eq15 eq17 -- superposition 17,15
  have eq28 (X0 X1 X2 : G) : (finv1 X1 X2 X0) = (finv0 (X1 ◇ X2) X0) := superpose eq17 eq16 -- superposition 16,17
  have eq33 (X0 X1 X2 : G) : (finv2 X0 ((finv0 (finv2 X0 X1) X1) ◇ X2)) = X2 := superpose eq24 eq20 -- superposition 20,24
  have eq35 (X0 X1 : G) : (X0 ◇ X0) = (finv2 X0 (finv0 (finv2 (X0 ◇ X0) X1) X1)) := superpose eq24 eq20 -- superposition 20,24
  have eq39 (X0 X1 X2 : G) : (finv1 (finv0 X1 X0) X1 (X2 ◇ X0)) = X2 := superpose eq15 eq18 -- superposition 18,15
  have eq48 (X0 X1 X2 : G) : ((X0 ◇ (finv2 X1 X0)) ◇ (finv3 (X1 ◇ X1) (finv2 X1 X0) X2)) = X2 := superpose eq19 eq21 -- superposition 21,19
  have eq49 (X0 X1 X2 X3 : G) : ((X0 ◇ (finv3 X1 X2 X0)) ◇ (finv3 ((X1 ◇ X2) ◇ X2) (finv3 X1 X2 X0) X3)) = X3 := superpose eq21 eq21 -- superposition 21,21
  have eq50 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (finv3 (finv0 X1 X0) X1 X2)) = X2 := superpose eq15 eq21 -- superposition 21,15
  have eq51 (X0 X1 X2 X3 : G) : ((X0 ◇ (X1 ◇ X2)) ◇ (finv3 (finv1 X1 X2 X0) (X1 ◇ X2) X3)) = X3 := superpose eq17 eq21 -- superposition 21,17
  have eq96 (X0 X1 X2 X3 : G) : (finv3 X2 X3 X0) = ((((X1 ◇ X1) ◇ X0) ◇ (X3 ◇ X2)) ◇ X3) := superpose eq21 eq14 -- superposition 14,21
  have eq106 (X0 X1 X2 X3 : G) : (finv0 X1 X0) = (((X2 ◇ X2) ◇ (((X3 ◇ X1) ◇ X1) ◇ X0)) ◇ (X1 ◇ X3)) := superpose eq14 eq16 -- superposition 16,14
  have eq109 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X3) ◇ (finv3 (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X3) ◇ X0)) ◇ (X3 ◇ X2)) X3 X4)) = X4 := superpose eq14 eq21 -- superposition 21,14
  have eq112 (X0 X1 X2 X3 X4 : G) : (finv1 X1 X2 X0) = (((X3 ◇ X3) ◇ (((X4 ◇ (X1 ◇ X2)) ◇ (X1 ◇ X2)) ◇ X0)) ◇ ((X1 ◇ X2) ◇ X4)) := superpose eq14 eq18 -- superposition 18,14
  have eq222 (X0 X1 X2 : G) : (X0 ◇ (finv3 (finv0 X1 (finv0 X1 X0)) X1 X2)) = X2 := superpose eq15 eq50 -- superposition 50,15
  have eq235 (X0 X1 : G) : (finv2 X1 X0) = (finv3 (finv0 X1 X1) X1 X0) := superpose eq50 eq20 -- superposition 20,50
  have eq366 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = ((finv0 (finv2 X1 X2) X2) ◇ X0) := superpose eq33 eq19 -- superposition 19,33
  have eq746 (X0 X1 : G) : ((X0 ◇ X0) ◇ (finv3 (X0 ◇ X0) (finv2 X0 (X0 ◇ X0)) X1)) = X1 := superpose eq19 eq48 -- superposition 48,19
  have eq871 (X0 X1 X2 X3 : G) : (finv3 X1 X2 (finv2 X3 X0)) = ((X0 ◇ (X2 ◇ X1)) ◇ X2) := superpose eq19 eq96 -- superposition 96,19
  have eq1261 (X0 X1 X2 X3 : G) : (finv0 X1 X2) = (((X3 ◇ X3) ◇ ((X0 ◇ X1) ◇ X2)) ◇ (X1 ◇ (finv0 X1 X0))) := superpose eq15 eq106 -- superposition 106,15
  have eq1278 (X0 X1 X2 : G) : (finv0 X1 X2) = ((finv0 ((X0 ◇ X1) ◇ X1) ((X2 ◇ ((X0 ◇ X1) ◇ X1)) ◇ ((X0 ◇ X1) ◇ X1))) ◇ (X1 ◇ X0)) := superpose eq106 eq106 -- superposition 106,106
  have eq1307 (X0 X1 X2 X3 : G) : (finv3 X2 X3 (X0 ◇ X1)) = (((finv0 X0 ((X1 ◇ X0) ◇ X0)) ◇ (X3 ◇ X2)) ◇ X3) := superpose eq106 eq96 -- superposition 96,106
  have eq1308 (X0 X1 : G) : (X0 ◇ X1) = (finv2 (((X1 ◇ X0) ◇ X0) ◇ ((X1 ◇ X0) ◇ X0)) (finv0 X0 ((X1 ◇ X0) ◇ X0))) := superpose eq106 eq20 -- superposition 20,106
  have eq1350 (X0 X1 : G) : (X0 ◇ X1) = (finv2 (((X1 ◇ X0) ◇ X0) ◇ ((X1 ◇ X0) ◇ X0)) (X1 ◇ X0)) := superpose eq16 eq1308 -- forward demodulation 1308,16
  have eq1351 (X0 X1 X2 X3 : G) : (finv3 X2 X3 (X0 ◇ X1)) = (((X1 ◇ X0) ◇ (X3 ◇ X2)) ◇ X3) := superpose eq16 eq1307 -- forward demodulation 1307,16
  have eq1375 (X0 X1 X2 : G) : (finv0 X1 X2) = ((X2 ◇ ((X0 ◇ X1) ◇ X1)) ◇ (X1 ◇ X0)) := superpose eq16 eq1278 -- forward demodulation 1278,16
  have eq1446 (X0 X1 X2 : G) : (X0 ◇ (finv3 (((finv0 X1 (finv0 X1 X0)) ◇ X1) ◇ X1) (finv3 (finv0 X1 (finv0 X1 X0)) X1 X0) X2)) = X2 := superpose eq222 eq49 -- superposition 49,222
  have eq1531 (X0 X1 X2 : G) : (X0 ◇ (finv3 ((finv0 X1 X0) ◇ X1) (finv3 (finv0 X1 (finv0 X1 X0)) X1 X0) X2)) = X2 := superpose eq15 eq1446 -- forward demodulation 1446,15
  have eq1535 (X0 X1 X2 : G) : (X0 ◇ (finv3 X0 (finv3 (finv0 X1 (finv0 X1 X0)) X1 X0) X2)) = X2 := superpose eq15 eq1531 -- forward demodulation 1531,15
  have eq2029 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ (finv3 (((X4 ◇ X4) ◇ (((X5 ◇ X3) ◇ X3) ◇ X2)) ◇ (X3 ◇ X5)) X3 X0)) ◇ X6)) ◇ ((finv3 (((X4 ◇ X4) ◇ (((X5 ◇ X3) ◇ X3) ◇ X2)) ◇ (X3 ◇ X5)) X3 X0) ◇ (X2 ◇ X3))) ◇ (finv3 (((X4 ◇ X4) ◇ (((X5 ◇ X3) ◇ X3) ◇ X2)) ◇ (X3 ◇ X5)) X3 X0)) = X6 := superpose eq109 eq14 -- superposition 14,109
  have eq2086 (X0 X1 X2 X3 X4 X5 X6 : G) : (finv3 (X2 ◇ X3) (finv3 (((X4 ◇ X4) ◇ (((X5 ◇ X3) ◇ X3) ◇ X2)) ◇ (X3 ◇ X5)) X3 X0) (((X0 ◇ (finv3 (((X4 ◇ X4) ◇ (((X5 ◇ X3) ◇ X3) ◇ X2)) ◇ (X3 ◇ X5)) X3 X0)) ◇ X6) ◇ (X1 ◇ X1))) = X6 := superpose eq1351 eq2029 -- forward demodulation 2029,1351
  have eq2192 (X0 X1 X2 X3 X6 : G) : (finv3 (X2 ◇ X3) (finv3 (finv0 X3 X2) X3 X0) (((X0 ◇ (finv3 (finv0 X3 X2) X3 X0)) ◇ X6) ◇ (X1 ◇ X1))) = X6 := superpose eq106 eq2086 -- forward demodulation 2086,106
  have eq6154 (X0 X1 X2 X3 X4 : G) : (finv3 X0 X1 (finv2 X2 X3)) = (finv3 X0 X1 (finv2 X4 X3)) := superpose eq871 eq871 -- superposition 871,871
  have eq6633 (X0 X1 X2 X3 X4 X5 : G) : (finv2 X5 X4) = ((X2 ◇ (X0 ◇ X1)) ◇ (finv3 (finv1 X0 X1 X2) (X0 ◇ X1) (finv2 X3 X4))) := superpose eq6154 eq51 -- superposition 51,6154
  have eq6634 (X3 X4 X5 : G) : (finv2 X3 X4) = (finv2 X5 X4) := superpose eq51 eq6633 -- forward demodulation 6633,51
  have eq6848 (X0 X1 X2 : G) : (finv0 (finv2 X0 X1) X1) = (X2 ◇ X2) := superpose eq6634 eq24 -- superposition 24,6634
  have eq7402 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq6848 eq24 -- superposition 24,6848
  have eq7421 (X0 X1 : G) : (X1 ◇ X1) = (finv2 X1 (X0 ◇ X0)) := superpose eq6848 eq35 -- superposition 35,6848
  have eq8028 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (X1 ◇ X2)) = (finv0 X1 ((X2 ◇ X1) ◇ X1)) := superpose eq7402 eq106 -- superposition 106,7402
  have eq8032 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) = (finv1 X1 X2 ((X3 ◇ (X1 ◇ X2)) ◇ (X1 ◇ X2))) := superpose eq7402 eq112 -- superposition 112,7402
  have eq8059 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq7402 eq23 -- superposition 23,7402
  have eq8066 (X0 X1 X2 X3 : G) : (X3 ◇ (X1 ◇ X2)) = ((X0 ◇ X0) ◇ ((X1 ◇ X2) ◇ X3)) := superpose eq18 eq8032 -- forward demodulation 8032,18
  have eq8068 (X0 X1 X2 : G) : (X2 ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ X2)) := superpose eq16 eq8028 -- forward demodulation 8028,16
  have eq8342 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((finv0 (finv2 X0 X1) X1) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq366 eq8059 -- superposition 8059,366
  have eq8501 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq6848 eq8342 -- superposition 8342,6848
  have eq8805 (X0 X1 X2 : G) : (finv0 X0 ((X1 ◇ X1) ◇ X2)) = (finv3 X0 (X0 ◇ X0) X2) := superpose eq1375 eq96 -- superposition 96,1375
  have eq11512 (X0 X1 X2 : G) : (finv2 X2 X0) = ((X1 ◇ X1) ◇ ((X0 ◇ ((finv2 X1 (X1 ◇ X1)) ◇ (X1 ◇ X1))) ◇ (finv2 X1 (X1 ◇ X1)))) := superpose eq871 eq746 -- superposition 746,871
  have eq11648 (X0 X1 X2 : G) : (finv2 X2 X0) = ((finv2 X1 (X1 ◇ X1)) ◇ (X0 ◇ ((finv2 X1 (X1 ◇ X1)) ◇ (X1 ◇ X1)))) := superpose eq8066 eq11512 -- forward demodulation 11512,8066
  have eq11696 (X0 X1 X2 : G) : (finv2 X2 X0) = ((X1 ◇ X1) ◇ (X0 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) := superpose eq7421 eq11648 -- forward demodulation 11648,7421
  have eq11720 (X0 X1 X2 : G) : (finv2 X2 X0) = (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) := superpose eq8068 eq11696 -- forward demodulation 11696,8068
  have eq11733 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ X0) = (finv2 X2 X0) := superpose eq8068 eq11720 -- forward demodulation 11720,8068
  have eq12972 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((finv3 X0 sK0 (X0 ◇ sK0)) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq1351 eq8501 -- superposition 8501,1351
  have eq13242 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((finv3 (finv0 sK0 X0) sK0 X0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq15 eq12972 -- superposition 12972,15
  have eq14441 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((finv3 (finv0 sK0 X1) sK0 X1) ◇ sK2) ◇ ((finv3 X0 sK1 (X0 ◇ sK1)) ◇ sK2))) := superpose eq1351 eq13242 -- superposition 13242,1351
  have eq19575 (X0 X1 X2 : G) : (finv0 X1 (finv0 (X0 ◇ X1) X2)) = ((finv0 (X0 ◇ X1) (X2 ◇ (X0 ◇ X1))) ◇ (X1 ◇ (finv0 X1 X0))) := superpose eq1261 eq1261 -- superposition 1261,1261
  have eq19766 (X0 X1 X2 : G) : (finv0 X1 (finv0 (X0 ◇ X1) X2)) = (X2 ◇ (X1 ◇ (finv0 X1 X0))) := superpose eq16 eq19575 -- forward demodulation 19575,16
  have eq19806 (X0 X1 X2 : G) : (X2 ◇ (X1 ◇ (finv0 X1 X0))) = (finv0 X1 (finv1 X0 X1 X2)) := superpose eq28 eq19766 -- forward demodulation 19766,28
  have eq49002 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((finv3 (finv0 sK0 X1) sK0 X1) ◇ sK2) ◇ ((finv3 (finv0 sK1 X0) sK1 X0) ◇ sK2))) := superpose eq15 eq14441 -- superposition 14441,15
  have eq49995 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((finv3 (finv0 sK0 X2) sK0 X2) ◇ sK2) ◇ (((X0 ◇ (sK1 ◇ (finv0 sK1 (finv2 X1 X0)))) ◇ sK1) ◇ sK2))) := superpose eq871 eq49002 -- superposition 49002,871
  have eq49996 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((finv3 (finv0 sK0 X2) sK0 X2) ◇ sK2) ◇ (((finv0 sK1 (finv1 (finv2 X1 X0) sK1 X0)) ◇ sK1) ◇ sK2))) := superpose eq19806 eq49995 -- forward demodulation 49995,19806
  have eq50002 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((finv3 (finv0 sK0 X2) sK0 X2) ◇ sK2) ◇ ((finv1 (finv2 X1 X0) sK1 X0) ◇ sK2))) := superpose eq15 eq49996 -- forward demodulation 49996,15
  have eq52724 (X0 X1 X2 : G) : (X2 ◇ X2) = (finv3 (finv0 X0 X1) X0 (X1 ◇ X0)) := superpose eq2192 eq22 -- superposition 22,2192
  have eq55378 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((finv2 sK0 sK0) ◇ sK2) ◇ ((finv1 (finv2 X0 X1) sK1 X1) ◇ sK2))) := superpose eq235 eq50002 -- superposition 50002,235
  have eq55496 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((finv2 sK0 sK0) ◇ sK2) ◇ ((finv1 (X0 ◇ X1) sK1 (X1 ◇ X0)) ◇ sK2))) := superpose eq1350 eq55378 -- superposition 55378,1350
  have eq58896 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((finv2 sK0 sK0) ◇ sK2) ◇ ((finv1 X0 sK1 (X1 ◇ (finv0 X1 X0))) ◇ sK2))) := superpose eq15 eq55496 -- superposition 55496,15
  have eq64470 (X0 : G) : sK0 ≠ (sK1 ◇ (((finv2 sK0 sK0) ◇ sK2) ◇ (X0 ◇ (finv0 X0 (finv0 sK1 sK2))))) := superpose eq25 eq58896 -- superposition 58896,25
  have eq64471 (X0 : G) : sK0 ≠ (sK1 ◇ (finv0 X0 (finv1 (finv0 sK1 sK2) X0 ((finv2 sK0 sK0) ◇ sK2)))) := superpose eq19806 eq64470 -- forward demodulation 64470,19806
  have eq65147 : sK0 ≠ (sK1 ◇ (finv0 sK1 (finv2 sK0 sK0))) := superpose eq39 eq64471 -- superposition 64471,39
  have eq65884 (X0 : G) : sK0 ≠ (sK1 ◇ (finv0 sK1 (finv2 X0 sK0))) := superpose eq6634 eq65147 -- superposition 65147,6634
  have eq123927 (X0 : G) : sK0 ≠ (sK1 ◇ (finv0 sK1 ((X0 ◇ X0) ◇ sK0))) := superpose eq11733 eq65884 -- superposition 65884,11733
  have eq123974 : sK0 ≠ (sK1 ◇ (finv3 sK1 (sK1 ◇ sK1) sK0)) := superpose eq8805 eq123927 -- forward demodulation 123927,8805
  have eq124041 (X0 : G) : sK0 ≠ (sK1 ◇ (finv3 sK1 (X0 ◇ X0) sK0)) := superpose eq7402 eq123974 -- superposition 123974,7402
  have eq124285 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 sK1 (finv3 (finv0 X0 X1) X0 (X1 ◇ X0)) sK0)) := superpose eq52724 eq124041 -- superposition 124041,52724
  have eq124289 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (finv3 sK1 (finv3 (finv0 X1 (finv0 X1 X0)) X1 X0) sK0)) := superpose eq15 eq124285 -- superposition 124285,15
  have eq124706 : sK0 ≠ sK0 := superpose eq1535 eq124289 -- superposition 124289,1535
  subsumption eq124706 rfl

theorem Equation42323216_implies_Equation163876110 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation163876110 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation129416953_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation129416953
#print axioms HNAllLaws.Equation129420890_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation129420890
#print axioms HNAllLaws.Equation129427563_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation129427563
#print axioms HNAllLaws.Equation129428290_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation129428290
#print axioms HNAllLaws.Equation157258878_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation157258878
#print axioms HNAllLaws.Equation157258932_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation157258932
#print axioms HNAllLaws.Equation163876110_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation163876110
