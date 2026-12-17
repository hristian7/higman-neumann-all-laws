import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward
import Mathlib.Data.Fintype.Card

namespace HNAllLaws

theorem Equation73173015_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation73173015 G) : Equation42323216 G := by
  have ontoSquare (y : G) : Function.Surjective (fun t => (y ◇ y) ◇ t) :=
    fun a => ⟨_, (h a y y).symm⟩
  have injSquare (y : G) : Function.Injective (fun t => (y ◇ y) ◇ t) :=
    Finite.injective_iff_surjective.mpr (ontoSquare y)
  let cube (y : G) := (y ◇ y) ◇ y
  have ontoCube (y : G) : Function.Surjective (cube y ◇ ·) := by
    intro a
    exact ⟨_, (injSquare y (h ((y ◇ y) ◇ a) y y)).symm⟩
  have h40 : Equation40 G := by
    intro a b
    let y := cube a
    obtain ⟨p, hp⟩ := ontoCube a a
    obtain ⟨q, hq⟩ := ontoCube a b
    have outer := (h y y p).symm.trans (h y y q)
    have inner := (Finite.injective_iff_surjective.mpr (ontoCube y)) (injSquare y outer)
    simpa only [y, hp, hq] using inner
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X2) ◇ (X1 ◇ X2)))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq19 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq21 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ X2)))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq22 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ (((X2 ◇ X2) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))))))) := superpose eq7 eq7 -- superposition 7,7
  have eq24 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ ((X2 ◇ X1) ◇ (X0 ◇ X0)))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq27 (X0 X1 : G) : ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ X0))) = X1 := superpose eq8 eq7 -- superposition 7,8
  have eq29 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X2))) = X1 := superpose eq8 eq27 -- superposition 27,8
  have eq40 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X0 ◇ ((X4 ◇ X5) ◇ ((((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))) ◇ X5)))) = X4 := superpose eq19 eq19 -- superposition 19,19
  have eq42 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ X3) ◇ ((X1 ◇ X1) ◇ X3)))) = X2 := superpose eq8 eq19 -- superposition 19,8
  have eq74 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq8 eq29 -- superposition 29,8
  have eq177 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X0 ◇ X0) ◇ ((X2 ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)))) = X2 := superpose eq8 eq24 -- superposition 24,8
  have eq298 (X0 X1 X2 X3 : G) : (X2 ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X3))))) = ((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (X0 ◇ X0))) := superpose eq22 eq21 -- superposition 21,22
  have eq315 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X1) = (X2 ◇ (X1 ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X3))))) := superpose eq27 eq298 -- forward demodulation 298,27
  have eq654 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = ((X0 ◇ X0) ◇ X0) := superpose eq42 eq42 -- superposition 42,42
  have eq872 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((X2 ◇ X2) ◇ X1) := superpose eq654 eq654 -- superposition 654,654
  have eq878 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (((X0 ◇ X0) ◇ X0) ◇ ((X2 ◇ X3) ◇ (X0 ◇ X3)))) = X2 := superpose eq654 eq19 -- superposition 19,654
  have eq884 (X0 : G) : sK0 ≠ (sK1 ◇ ((((sK0 ◇ sK0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq654 eq15 -- superposition 15,654
  have eq1122 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq654 eq884 -- superposition 884,654
  have eq2122 (X0 X1 X2 X3 : G) : (X2 ◇ (X0 ◇ X0)) = ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ ((X2 ◇ X3) ◇ (X1 ◇ X3)))) := superpose eq8 eq315 -- superposition 315,8
  have eq2265 (X0 X2 : G) : (X2 ◇ (X0 ◇ X0)) = X2 := superpose eq878 eq2122 -- forward demodulation 2122,878
  have eq2511 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X0 ◇ (X1 ◇ X1)))) = X0 := superpose eq2265 eq177 -- superposition 177,2265
  have eq2537 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq2265 eq2511 -- forward demodulation 2511,2265
  have eq3193 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X0) = (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X3) ◇ (X2 ◇ X3))) := superpose eq2265 eq40 -- superposition 40,2265
  have eq3208 (X0 X1 X2 X3 X4 X5 X6 : G) : (X2 ◇ ((X0 ◇ X3) ◇ ((((X1 ◇ X1) ◇ X4) ◇ ((X2 ◇ X5) ◇ (X4 ◇ X5))) ◇ X3))) = ((X1 ◇ X1) ◇ (X0 ◇ (X6 ◇ X6))) := superpose eq40 eq29 -- superposition 29,40
  have eq3259 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ ((X0 ◇ X3) ◇ ((((X1 ◇ X1) ◇ X4) ◇ ((X2 ◇ X5) ◇ (X4 ◇ X5))) ◇ X3))) := superpose eq2265 eq3208 -- forward demodulation 3208,2265
  have eq3396 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ ((X0 ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) := superpose eq3193 eq3259 -- forward demodulation 3259,3193
  have eq3898 (X0 X1 X2 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0) ◇ sK2) ◇ (((X2 ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq872 eq1122 -- superposition 1122,872
  have eq3968 (X0 X1 X2 : G) : sK0 ≠ ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ (X1 ◇ X1)) ◇ sK0)) := superpose eq3396 eq3898 -- forward demodulation 3898,3396
  have eq4192 (X0 X2 : G) : sK0 ≠ ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ sK0)) := superpose eq74 eq3968 -- forward demodulation 3968,74
  subsumption eq4192 eq2537

theorem Equation42323216_implies_Equation73173015 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73173015 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73285871 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73285871 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73288447 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73288447 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation73292531 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation73292531 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation89177565_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation89177565 G) : Equation42323216 G := by
  let cube (y : G) := (y ◇ y) ◇ y
  have ontoCube (y : G) : Function.Surjective (cube y ◇ ·) :=
    fun a => ⟨_, (h a y y).symm⟩
  have ontoSquare (y : G) : Function.Surjective (fun t => (y ◇ y) ◇ t) := by
    apply Finite.injective_iff_surjective.mp
    intro a b hab
    exact (h a y y).trans
      ((congrArg (fun t => cube y ◇ ((t ◇ y) ◇ (y ◇ y))) hab).trans (h b y y).symm)
  have h40 : Equation40 G := by
    intro a b
    let y := cube a
    obtain ⟨p, hp⟩ := ontoCube a a
    obtain ⟨q, hq⟩ := ontoCube a b
    obtain ⟨x, hx⟩ := ontoSquare y y
    have outer := (h x y p).symm.trans (h x y q)
    have inner := (Finite.injective_iff_surjective.mpr (ontoCube y)) outer
    simpa only [hx, y, hp, hq] using inner
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X1) ◇ ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (X1 ◇ X2))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq19 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ X1) ◇ ((((X0 ◇ X0) ◇ X2) ◇ X3) ◇ (X1 ◇ X3))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq22 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X1) ◇ (X0 ◇ (X1 ◇ ((((X1 ◇ X1) ◇ X0) ◇ X2) ◇ (X1 ◇ X2))))) = X1 := superpose eq7 eq7 -- superposition 7,7
  have eq24 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X1) ◇ ((X0 ◇ X0) ◇ (X1 ◇ ((X1 ◇ X1) ◇ X2)))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq26 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X1) ◇ ((((X0 ◇ X0) ◇ X2) ◇ X1) ◇ (X0 ◇ X0))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq27 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ X2) ◇ ((((X1 ◇ X1) ◇ X0) ◇ X3) ◇ (X1 ◇ X3))) ◇ X0)) = X2 := superpose eq7 eq7 -- superposition 7,7
  have eq30 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ ((X1 ◇ X1) ◇ X3))) = X2 := superpose eq8 eq19 -- superposition 19,8
  have eq37 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X1) ◇ X2) ◇ (X0 ◇ (X2 ◇ ((((X1 ◇ X1) ◇ X0) ◇ X4) ◇ (X3 ◇ X4))))) = X3 := superpose eq19 eq19 -- superposition 19,19
  have eq39 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((X0 ◇ X0) ◇ (X2 ◇ ((X1 ◇ X1) ◇ X3)))) = X3 := superpose eq8 eq19 -- superposition 19,8
  have eq45 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X2)) ◇ (X0 ◇ X0)) = X2 := superpose eq8 eq19 -- superposition 19,8
  have eq71 (X0 X1 X2 : G) : (X1 ◇ X1) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X2 ◇ X2)) := superpose eq8 eq45 -- superposition 45,8
  have eq90 (X0 X1 X2 : G) : (X1 ◇ ((X1 ◇ X1) ◇ X0)) = (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X2 ◇ X2) ◇ X0)) := superpose eq24 eq24 -- superposition 24,24
  have eq312 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ X0) ◇ ((X1 ◇ X1) ◇ (X0 ◇ ((X0 ◇ X0) ◇ (X0 ◇ (X2 ◇ X2)))))) = X0 := superpose eq71 eq22 -- superposition 22,71
  have eq341 (X0 X2 : G) : (X0 ◇ (X2 ◇ X2)) = X0 := superpose eq24 eq312 -- forward demodulation 312,24
  have eq639 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X0 ◇ X0))) = X1 := superpose eq341 eq30 -- superposition 30,341
  have eq640 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ X0) ◇ X2)) ◇ X0) = X2 := superpose eq30 eq19 -- superposition 19,30
  have eq685 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq341 eq639 -- forward demodulation 639,341
  have eq1301 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ ((X1 ◇ X1) ◇ X0)))) ◇ (X0 ◇ (X1 ◇ X1))) = X3 := superpose eq39 eq26 -- superposition 26,39
  have eq1312 (X0 X1 X2 X3 : G) : (X0 ◇ (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X3) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0)))) ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1)))) = X3 := superpose eq39 eq26 -- superposition 26,39
  have eq1346 (X0 X1 X2 X3 : G) : (X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X3) ◇ ((X2 ◇ X2) ◇ ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X0))))) = X3 := superpose eq341 eq1312 -- forward demodulation 1312,341
  have eq1355 (X0 X1 X2 X3 : G) : (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ (X3 ◇ ((X1 ◇ X1) ◇ X0)))) ◇ X0) = X3 := superpose eq341 eq1301 -- forward demodulation 1301,341
  have eq1406 (X0 X1 X3 : G) : (X0 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X3) ◇ ((X1 ◇ X1) ◇ X0))) = X3 := superpose eq685 eq1346 -- forward demodulation 1346,685
  have eq1412 (X0 X1 X3 : G) : ((X3 ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0) = X3 := superpose eq685 eq1355 -- forward demodulation 1355,685
  have eq1433 (X0 X1 X3 : G) : (X0 ◇ (((X1 ◇ X1) ◇ X3) ◇ ((X1 ◇ X1) ◇ X0))) = X3 := superpose eq341 eq1406 -- forward demodulation 1406,341
  have eq1496 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((((X0 ◇ X0) ◇ X2) ◇ X3) ◇ (X0 ◇ X3))) = (((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ X2)) := superpose eq1412 eq27 -- superposition 27,1412
  have eq1543 (X0 X1 X2 X3 : G) : (X0 ◇ ((X0 ◇ X0) ◇ X2)) = ((X1 ◇ X1) ◇ ((((X0 ◇ X0) ◇ X2) ◇ X3) ◇ (X0 ◇ X3))) := superpose eq90 eq1496 -- forward demodulation 1496,90
  have eq3216 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ (X1 ◇ X3))) ◇ X0) = (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((X1 ◇ X1) ◇ X1)) ◇ (X0 ◇ X2)) := superpose eq640 eq27 -- superposition 27,640
  have eq3231 (X0 X1 X2 X3 : G) : (X0 ◇ X3) = ((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X3)) ◇ X0)) := superpose eq640 eq1412 -- superposition 1412,640
  have eq3238 (X0 X1 X3 : G) : (X0 ◇ X3) = ((X1 ◇ X1) ◇ (X3 ◇ X0)) := superpose eq685 eq3231 -- forward demodulation 3231,685
  have eq3251 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1)) ◇ ((((X1 ◇ X1) ◇ X2) ◇ X3) ◇ (X1 ◇ X3))) ◇ X0) = (X1 ◇ (X0 ◇ X2)) := superpose eq685 eq3216 -- forward demodulation 3216,685
  have eq3290 (X0 X1 X2 : G) : (X1 ◇ (X0 ◇ X2)) = ((X1 ◇ ((X1 ◇ X1) ◇ X2)) ◇ X0) := superpose eq1543 eq3251 -- forward demodulation 3251,1543
  have eq4691 (X0 X1 X2 X3 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ ((((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ X3) ◇ (X0 ◇ X3))) := superpose eq37 eq640 -- superposition 640,37
  have eq4783 (X0 X1 X2 X3 : G) : (X0 ◇ X2) = ((X0 ◇ X3) ◇ (((X1 ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X2)) ◇ X3)) := superpose eq3238 eq4691 -- forward demodulation 4691,3238
  have eq4975 (X0 X1 X2 X3 : G) : (X0 ◇ X2) = ((X0 ◇ X3) ◇ ((X1 ◇ X1) ◇ (X3 ◇ X2))) := superpose eq3290 eq4783 -- forward demodulation 4783,3290
  have eq5127 (X0 X2 X3 : G) : (X0 ◇ X2) = ((X0 ◇ X3) ◇ (X2 ◇ X3)) := superpose eq3238 eq4975 -- forward demodulation 4975,3238
  have eq5389 : sK0 ≠ (sK1 ◇ (((sK1 ◇ sK1) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq5127 eq9 -- superposition 9,5127
  subsumption eq5389 eq1433

theorem Equation42323216_implies_Equation89177565 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation89177565 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation90206751 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation90206751 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation90209038 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation90209038 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation90214894 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation90214894 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

set_option maxHeartbeats 1500000 in
theorem Equation90265736_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation90265736 G) : Equation42323216 G := by
  have h40 : Equation40 G := by
    have onto0 (y z w : G) : Function.Surjective (fun v => (((y ◇ z) ◇ w) ◇ v)) := by
      intro t
      have inj : Function.Injective (fun x : G => (((y ◇ z) ◇ w) ◇ ((((x ◇ x) ◇ x) ◇ (z ◇ y)) ◇ w))) := by
        intro a b hab
        exact (h a y z w).trans
          ((congrArg (fun hole : G => hole) hab).trans (h b y z w).symm)
      obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
      exact ⟨((((a ◇ a) ◇ a) ◇ (z ◇ y)) ◇ w), ha⟩
    let finv0 (y z w t : G) : G := Classical.choose (onto0 y z w t)
    have h0r (y z w a : G) : (((y ◇ z) ◇ w) ◇ (finv0 y z w a)) = a := Classical.choose_spec (onto0 y z w a)
    have h0l (y z w a : G) : finv0 y z w (((y ◇ z) ◇ w) ◇ a) = a :=
      Finite.injective_iff_surjective.mpr (onto0 y z w) (h0r y z w (((y ◇ z) ◇ w) ◇ a))
    have onto1 (w : G) : Function.Surjective (fun v => (v ◇ w)) := by
      intro t
      have inj : Function.Injective (fun x : G => ((((x ◇ x) ◇ x) ◇ (t ◇ t)) ◇ w)) := by
        intro a b hab
        exact (h a t t w).trans
          ((congrArg (fun hole : G => (((t ◇ t) ◇ w) ◇ hole)) hab).trans (h b t t w).symm)
      obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
      exact ⟨(((a ◇ a) ◇ a) ◇ (t ◇ t)), ha⟩
    let finv1 (w t : G) : G := Classical.choose (onto1 w t)
    have h1r (w a : G) : ((finv1 w a) ◇ w) = a := Classical.choose_spec (onto1 w a)
    have h1l (w a : G) : finv1 w (a ◇ w) = a :=
      Finite.injective_iff_surjective.mpr (onto1 w) (h1r w (a ◇ w))
    have onto2 (z y : G) : Function.Surjective (fun v => (v ◇ (z ◇ y))) := by
      intro t
      have inj : Function.Injective (fun x : G => (((x ◇ x) ◇ x) ◇ (z ◇ y))) := by
        intro a b hab
        exact (h a y z t).trans
          ((congrArg (fun hole : G => (((y ◇ z) ◇ t) ◇ (hole ◇ t))) hab).trans (h b y z t).symm)
      obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
      exact ⟨((a ◇ a) ◇ a), ha⟩
    let finv2 (z y t : G) : G := Classical.choose (onto2 z y t)
    have h2r (z y a : G) : ((finv2 z y a) ◇ (z ◇ y)) = a := Classical.choose_spec (onto2 z y a)
    have h2l (z y a : G) : finv2 z y (a ◇ (z ◇ y)) = a :=
      Finite.injective_iff_surjective.mpr (onto2 z y) (h2r z y (a ◇ (z ◇ y)))
    by_contra nh
    simp only [not_forall] at nh
    obtain ⟨sK0, sK1, nh⟩ := nh
    have eq12 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X3) ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3)) = X0 := mod_symm (h ..)
    have eq13 (X0 X1 X2 X3 : G) : (((X0 ◇ X1) ◇ X2) ◇ (finv0 X0 X1 X2 X3)) = X3 := mod_symm (h0r ..)
    have eq14 (X0 X1 X2 X3 : G) : (finv0 X0 X1 X2 (((X0 ◇ X1) ◇ X2) ◇ X3)) = X3 := mod_symm (h0l ..)
    have eq15 (X0 X1 : G) : ((finv1 X0 X1) ◇ X0) = X1 := mod_symm (h1r ..)
    have eq16 (X0 X1 : G) : (finv1 X0 (X1 ◇ X0)) = X1 := mod_symm (h1l ..)
    have eq17 (X0 X1 X2 : G) : ((finv2 X0 X1 X2) ◇ (X0 ◇ X1)) = X2 := mod_symm (h2r ..)
    have eq18 (X0 X1 X2 : G) : (finv2 X0 X1 (X2 ◇ (X0 ◇ X1))) = X2 := mod_symm (h2l ..)
    have eq19 : (sK0 ◇ sK0) ≠ (sK1 ◇ sK1) := mod_symm nh
    have eq22 (X0 X1 X2 : G) : (finv2 X1 X2 X0) = (finv1 (X1 ◇ X2) X0) := superpose eq17 eq16 -- superposition 16,17
    have eq23 (X0 X1 X2 : G) : (finv2 (finv1 X1 X0) X1 (X2 ◇ X0)) = X2 := superpose eq15 eq18 -- superposition 18,15
    have eq26 (X0 X1 X2 X3 : G) : ((X0 ◇ X2) ◇ (finv0 (finv1 X1 X0) X1 X2 X3)) = X3 := superpose eq15 eq13 -- superposition 13,15
    have eq27 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ X3) ◇ (finv0 (finv2 X1 X2 X0) (X1 ◇ X2) X3 X4)) = X4 := superpose eq17 eq13 -- superposition 13,17
    have eq29 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (finv0 (X1 ◇ X2) X3 (finv0 X1 X2 X3 X0) X4)) = X4 := superpose eq13 eq13 -- superposition 13,13
    have eq32 (X0 X1 X2 X3 : G) : ((X1 ◇ X2) ◇ X3) = (finv1 (finv0 X1 X2 X3 X0) X0) := superpose eq13 eq16 -- superposition 16,13
    have eq46 (X0 X1 X2 X3 X4 X5 : G) : (finv0 ((X1 ◇ X2) ◇ X3) (finv0 X1 X2 X3 X0) X4 ((X0 ◇ X4) ◇ X5)) = X5 := superpose eq13 eq14 -- superposition 14,13
    have eq71 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ (finv0 (X3 ◇ X3) X3 (X2 ◇ X1) X0)) ◇ X0) = X3 := superpose eq13 eq12 -- superposition 12,13
    have eq75 (X0 X1 X2 X3 : G) : ((((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3) = (finv0 X1 X2 X3 X0) := superpose eq12 eq14 -- superposition 14,12
    have eq76 (X0 X1 X2 X3 : G) : ((X2 ◇ X1) ◇ X3) = (finv2 (((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X2)) X3 X0) := superpose eq12 eq18 -- superposition 18,12
    have eq210 (X0 X1 X2 X3 X4 : G) : (finv0 X1 X2 (finv0 (finv1 X3 X1) X3 X2 X0) (X0 ◇ X4)) = X4 := superpose eq26 eq14 -- superposition 14,26
    have eq276 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (finv0 X0 X4 (finv0 (finv2 X2 X3 X0) (X2 ◇ X3) X4 X1) X5)) = X5 := superpose eq17 eq29 -- superposition 29,17
    have eq922 (X0 X1 X2 X3 : G) : (finv0 X1 X2 (finv0 (X0 ◇ X0) X0 (X2 ◇ X1) X3) X0) = X3 := superpose eq71 eq14 -- superposition 14,71
    have eq1082 (X0 X1 X2 X3 : G) : (finv0 (X3 ◇ X3) X3 (X1 ◇ X0) (finv0 X0 X1 X2 X3)) = X2 := superpose eq75 eq14 -- superposition 14,75
    have eq1094 (X0 X1 X2 X3 : G) : (((X3 ◇ X3) ◇ X3) ◇ (X1 ◇ X0)) = (finv1 X2 (finv0 X0 X1 X2 X3)) := superpose eq75 eq16 -- superposition 16,75
    have eq1631 (X0 X1 X2 X3 : G) : (finv0 X1 (finv1 X1 X0) (finv0 (X2 ◇ X2) X2 X0 X3) X2) = X3 := superpose eq15 eq922 -- superposition 922,15
    have eq2269 (X0 X1 X2 X3 X4 : G) : (finv0 X3 X2 X0 X4) = (finv0 X1 (finv1 X1 (X2 ◇ X3)) X0 X4) := superpose eq1082 eq1631 -- superposition 1631,1082
    have eq3241 (X0 X1 X2 X3 X4 : G) : (finv1 (finv0 X0 X1 X2 X3) X3) = ((X4 ◇ (finv1 X4 (X1 ◇ X0))) ◇ X2) := superpose eq2269 eq32 -- superposition 32,2269
    have eq3261 (X0 X1 X2 X4 : G) : ((X0 ◇ X1) ◇ X2) = ((X4 ◇ (finv1 X4 (X1 ◇ X0))) ◇ X2) := superpose eq32 eq3241 -- forward demodulation 3241,32
    have eq3921 (X0 X1 X2 X3 X4 : G) : (X4 ◇ (finv1 X4 (X1 ◇ X0))) = (finv2 X2 X3 ((X0 ◇ X1) ◇ (X2 ◇ X3))) := superpose eq3261 eq18 -- superposition 18,3261
    have eq3930 (X0 X1 X4 : G) : (X0 ◇ X1) = (X4 ◇ (finv1 X4 (X1 ◇ X0))) := superpose eq18 eq3921 -- forward demodulation 3921,18
    have eq4276 (X0 X1 X2 X3 X4 X5 X6 : G) : (finv1 (X5 ◇ X6) (X1 ◇ X0)) = (finv0 ((X2 ◇ X3) ◇ X4) (finv0 X2 X3 X4 X5) X6 (X0 ◇ X1)) := superpose eq3930 eq46 -- superposition 46,3930
    have eq4287 (X0 X1 X2 X3 X4 : G) : (finv0 X2 X3 X4 (X0 ◇ X1)) = (finv1 ((X2 ◇ X3) ◇ X4) (X1 ◇ X0)) := superpose eq3930 eq14 -- superposition 14,3930
    have eq4302 (X0 X1 X2 X3 X4 : G) : (finv0 X2 X3 X4 (X0 ◇ X1)) = (finv2 (X2 ◇ X3) X4 (X1 ◇ X0)) := superpose eq22 eq4287 -- forward demodulation 4287,22
    have eq4313 (X0 X1 X2 X3 X4 X5 X6 : G) : (finv0 ((X2 ◇ X3) ◇ X4) (finv0 X2 X3 X4 X5) X6 (X0 ◇ X1)) = (finv2 X5 X6 (X1 ◇ X0)) := superpose eq22 eq4276 -- forward demodulation 4276,22
    have eq6536 (X0 X1 X2 X3 X4 : G) : (finv1 X0 (finv0 X1 X2 X0 X3)) = (finv1 X4 (finv0 X1 X2 X4 X3)) := superpose eq1094 eq1094 -- superposition 1094,1094
    have eq6559 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X2) ◇ X4) = (finv2 (finv1 X0 (finv0 X1 X2 X0 X3)) X4 X3) := superpose eq1094 eq76 -- superposition 76,1094
    have eq12078 (X0 X1 X2 X3 X4 X5 X6 : G) : (finv1 X6 X0) = (finv1 X1 (finv0 ((X2 ◇ X3) ◇ X4) (finv0 X2 X3 X4 X5) X1 ((X5 ◇ X6) ◇ X0))) := superpose eq46 eq6536 -- superposition 6536,46
    have eq12181 (X0 X1 X5 X6 : G) : (finv1 X6 X0) = (finv1 X1 (finv2 X5 X1 (X0 ◇ (X5 ◇ X6)))) := superpose eq4313 eq12078 -- forward demodulation 12078,4313
    have eq12469 (X0 X1 X2 X3 : G) : (finv1 X3 (finv2 X2 X3 X0)) = (finv1 X1 (finv2 X2 X1 X0)) := superpose eq17 eq12181 -- superposition 12181,17
    have eq12490 (X0 X1 X2 X3 : G) : ((finv1 X0 X1) ◇ X2) = (finv2 X3 X2 (X1 ◇ (X3 ◇ X0))) := superpose eq12181 eq15 -- superposition 15,12181
    have eq12871 (X0 X1 X2 X3 : G) : (finv2 X1 X3 X2) = ((finv1 X0 (finv2 X1 X0 X2)) ◇ X3) := superpose eq12469 eq15 -- superposition 15,12469
    have eq13099 (X0 X1 X2 X3 : G) : (finv2 (finv1 X1 X2) X3 (X0 ◇ X2)) = ((finv1 X1 X0) ◇ X3) := superpose eq23 eq12871 -- superposition 12871,23
    have eq13796 (X0 X1 X2 X3 X4 X5 : G) : (finv2 (X2 ◇ X3) X5 (X4 ◇ X0)) = ((finv1 (finv0 (finv1 X1 X2) X1 X3 X0) X4) ◇ X5) := superpose eq26 eq12490 -- superposition 12490,26
    have eq13900 (X0 X1 X2 X3 X4 X5 : G) : (finv0 X2 X3 X5 (X0 ◇ X4)) = ((finv1 (finv0 (finv1 X1 X2) X1 X3 X0) X4) ◇ X5) := superpose eq4302 eq13796 -- forward demodulation 13796,4302
    have eq19926 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X2) ◇ X3) = (finv2 (finv1 (finv0 (finv1 X4 X1) X4 X2 X5) X0) X3 (X5 ◇ X0)) := superpose eq210 eq6559 -- superposition 6559,210
    have eq19966 (X1 X2 X3 X4 X5 : G) : ((X1 ◇ X2) ◇ X3) = ((finv1 (finv0 (finv1 X4 X1) X4 X2 X5) X5) ◇ X3) := superpose eq13099 eq19926 -- forward demodulation 19926,13099
    have eq19986 (X1 X2 X3 X5 : G) : ((X1 ◇ X2) ◇ X3) = (finv0 X1 X2 X3 (X5 ◇ X5)) := superpose eq13900 eq19966 -- forward demodulation 19966,13900
    have eq20401 (X0 X1 X2 X3 X4 X5 : G) : (X5 ◇ X5) = (X4 ◇ ((X0 ◇ X1) ◇ (finv0 (finv2 X2 X3 X0) (X2 ◇ X3) X1 X4))) := superpose eq19986 eq276 -- superposition 276,19986
    have eq20408 (X4 X5 : G) : (X4 ◇ X4) = (X5 ◇ X5) := superpose eq27 eq20401 -- forward demodulation 20401,27
    have eq21694 (X0 : G) : (X0 ◇ X0) ≠ (sK0 ◇ sK0) := superpose eq20408 eq19 -- superposition 19,20408
    subsumption eq21694 eq20408
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ X3) ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3)) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X0 ◇ X0) = (X1 ◇ X1) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq20 (X0 X1 X2 X3 X4 X5 : G) : ((X0 ◇ X4) ◇ ((((X5 ◇ X5) ◇ X5) ◇ (((((X0 ◇ X0) ◇ X0) ◇ (X2 ◇ X1)) ◇ X3) ◇ ((X1 ◇ X2) ◇ X3))) ◇ X4)) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq25 (X0 X1 X2 X3 X4 : G) : (((X1 ◇ X2) ◇ X3) ◇ ((((X0 ◇ X0) ◇ X4) ◇ (X2 ◇ X1)) ◇ X3)) = X4 := superpose eq8 eq7 -- superposition 7,8
  have eq28 (X0 X1 X2 X3 X4 X5 : G) : (((((((X0 ◇ X0) ◇ X0) ◇ (X1 ◇ X2)) ◇ X3) ◇ ((X2 ◇ X1) ◇ X3)) ◇ X4) ◇ ((((X5 ◇ X5) ◇ X5) ◇ X0) ◇ X4)) = X5 := superpose eq7 eq7 -- superposition 7,7
  have eq31 (X0 X1 X2 : G) : (((X1 ◇ (X1 ◇ X1)) ◇ X2) ◇ ((X0 ◇ X0) ◇ X2)) = X1 := superpose eq8 eq7 -- superposition 7,8
  have eq32 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ ((((X0 ◇ X0) ◇ X0) ◇ (X3 ◇ (X3 ◇ X3))) ◇ (X2 ◇ X1))) ◇ X0) = X3 := superpose eq7 eq7 -- superposition 7,7
  have eq34 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ (((X3 ◇ X3) ◇ X3) ◇ (X2 ◇ X1))) ◇ (X0 ◇ X0)) = X3 := superpose eq8 eq7 -- superposition 7,8
  have eq36 (X0 X1 X2 X3 : G) : (((X1 ◇ (X0 ◇ X0)) ◇ X2) ◇ ((X3 ◇ X3) ◇ X2)) = X1 := superpose eq8 eq31 -- superposition 31,8
  have eq40 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ ((X2 ◇ X2) ◇ (X1 ◇ (X1 ◇ X1)))) = X1 := superpose eq8 eq31 -- superposition 31,8
  have eq46 (X0 X1 X2 : G) : (((X1 ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ (X0 ◇ X0)) = X1 := superpose eq8 eq31 -- superposition 31,8
  have eq96 (X0 X1 X2 X3 : G) : (((X1 ◇ (X2 ◇ X2)) ◇ (X3 ◇ X3)) ◇ (X0 ◇ X0)) = X1 := superpose eq8 eq36 -- superposition 36,8
  have eq184 (X0 X1 : G) : (X0 ◇ X0) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq36 eq40 -- superposition 40,36
  have eq346 (X0 X1 X2 : G) : (X0 ◇ (X0 ◇ X0)) = (X0 ◇ ((X2 ◇ X2) ◇ (X1 ◇ X1))) := superpose eq34 eq36 -- superposition 36,34
  have eq359 (X0 X1 : G) : (X0 ◇ (X0 ◇ X0)) = (X0 ◇ (X1 ◇ X1)) := superpose eq184 eq346 -- forward demodulation 346,184
  have eq496 (X0 X1 X2 : G) : ((((X1 ◇ (X1 ◇ X1)) ◇ (X2 ◇ X2)) ◇ ((X0 ◇ X0) ◇ (X0 ◇ X0))) ◇ (X0 ◇ X0)) = X1 := superpose eq36 eq32 -- superposition 32,36
  have eq519 (X1 : G) : (X1 ◇ (X1 ◇ X1)) = X1 := superpose eq96 eq496 -- forward demodulation 496,96
  have eq550 (X0 X1 X2 X3 : G) : (((X1 ◇ X2) ◇ ((((X3 ◇ X3) ◇ X3) ◇ X0) ◇ (X2 ◇ X1))) ◇ X3) = X0 := superpose eq519 eq32 -- superposition 32,519
  have eq551 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq519 eq359 -- superposition 359,519
  have eq552 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X2) ◇ X0)) = X0 := superpose eq519 eq40 -- superposition 40,519
  have eq1075 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X1 ◇ X2) ◇ ((((X0 ◇ X0) ◇ X0) ◇ (((((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X3 ◇ X3) ◇ X4)) ◇ (X5 ◇ X6)) ◇ X7) ◇ ((X6 ◇ X5) ◇ X7))) ◇ (X2 ◇ X1))) ◇ X0) = X4 := superpose eq20 eq25 -- superposition 25,20
  have eq1111 (X3 X4 X5 X6 X7 : G) : (((((((X3 ◇ X3) ◇ X4) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X3 ◇ X3) ◇ X4)) ◇ (X5 ◇ X6)) ◇ X7) ◇ ((X6 ◇ X5) ◇ X7)) = X4 := superpose eq550 eq1075 -- forward demodulation 1075,550
  have eq1194 (X4 X5 X6 X7 : G) : (((X4 ◇ (X5 ◇ X6)) ◇ X7) ◇ ((X6 ◇ X5) ◇ X7)) = X4 := superpose eq552 eq1111 -- forward demodulation 1111,552
  have eq1919 (X0 X1 X2 : G) : ((((((X0 ◇ X0) ◇ X0) ◇ ((X0 ◇ X0) ◇ X0)) ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1)) = X0 := superpose eq28 eq36 -- superposition 36,28
  have eq1977 (X0 X1 X2 : G) : ((X0 ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1)) = X0 := superpose eq552 eq1919 -- forward demodulation 1919,552
  have eq2252 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X1)) := superpose eq8 eq1977 -- superposition 1977,8
  have eq2519 (X0 X1 X2 X3 X4 : G) : (X0 ◇ ((((X3 ◇ X3) ◇ X4) ◇ ((X1 ◇ X1) ◇ (X0 ◇ (X0 ◇ X0)))) ◇ (X2 ◇ X2))) = X4 := superpose eq46 eq25 -- superposition 25,46
  have eq2580 (X0 X1 X3 X4 : G) : (X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X1 ◇ X1) ◇ (X0 ◇ (X0 ◇ X0))))) = X4 := superpose eq551 eq2519 -- forward demodulation 2519,551
  have eq2625 (X0 X3 X4 : G) : (X0 ◇ (((X3 ◇ X3) ◇ X4) ◇ ((X0 ◇ X0) ◇ X0))) = X4 := superpose eq2252 eq2580 -- forward demodulation 2580,2252
  have eq2921 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ (X1 ◇ X1)) ◇ X2) = ((X0 ◇ X4) ◇ ((X2 ◇ (X3 ◇ X3)) ◇ X4)) := superpose eq36 eq1194 -- superposition 1194,36
  have eq3047 (X0 X1 X2 X3 : G) : ((X0 ◇ (X1 ◇ X2)) ◇ X3) = (X0 ◇ (X3 ◇ (X2 ◇ X1))) := superpose eq1194 eq1977 -- superposition 1977,1194
  have eq3182 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ (X1 ◇ X1)) ◇ X2) = ((X0 ◇ X4) ◇ (X2 ◇ (X4 ◇ (X3 ◇ X3)))) := superpose eq3047 eq2921 -- forward demodulation 2921,3047
  have eq3293 (X0 X1 X2 X4 : G) : ((X0 ◇ (X1 ◇ X1)) ◇ X2) = ((X0 ◇ X4) ◇ (X2 ◇ X4)) := superpose eq551 eq3182 -- forward demodulation 3182,551
  have eq3376 (X0 X1 X2 X4 : G) : (X0 ◇ (X2 ◇ (X1 ◇ X1))) = ((X0 ◇ X4) ◇ (X2 ◇ X4)) := superpose eq3047 eq3293 -- forward demodulation 3293,3047
  have eq3450 (X0 X2 X4 : G) : (X0 ◇ X2) = ((X0 ◇ X4) ◇ (X2 ◇ X4)) := superpose eq551 eq3376 -- forward demodulation 3376,551
  have eq3583 : sK0 ≠ (sK1 ◇ (((sK1 ◇ sK1) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq3450 eq9 -- superposition 9,3450
  subsumption eq3583 eq2625

theorem Equation42323216_implies_Equation90265736 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation90265736 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation105877422 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation105877422 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation73173015_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation73173015
#print axioms HNAllLaws.Equation42323216_implies_Equation73285871
#print axioms HNAllLaws.Equation42323216_implies_Equation73288447
#print axioms HNAllLaws.Equation42323216_implies_Equation73292531
#print axioms HNAllLaws.Equation89177565_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation89177565
#print axioms HNAllLaws.Equation42323216_implies_Equation90206751
#print axioms HNAllLaws.Equation42323216_implies_Equation90209038
#print axioms HNAllLaws.Equation42323216_implies_Equation90214894
#print axioms HNAllLaws.Equation90265736_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation90265736
#print axioms HNAllLaws.Equation42323216_implies_Equation105877422
