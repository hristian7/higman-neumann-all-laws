import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward
import Mathlib.Data.Fintype.Card

namespace HNAllLaws

theorem Equation157258961_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation157258961 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X0)) ◇ (((X3 ◇ X3) ◇ X4) ◇ X2)) ◇ X4) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (((X6 ◇ X6) ◇ X7) ◇ (((X2 ◇ X2) ◇ (X3 ◇ X0)) ◇ (((X4 ◇ X4) ◇ X5) ◇ X3)))) ◇ X7) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (X2 ◇ X3)) ◇ X0) ◇ (((X4 ◇ X4) ◇ X2) ◇ X0)) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ X4) ◇ (((X5 ◇ X5) ◇ ((X3 ◇ X3) ◇ X2)) ◇ X4)) := superpose eq9 eq9 -- superposition 9,9
  have eq13 (X0 X1 X2 X3 : G) : (X0 ◇ (((X3 ◇ X3) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2)) = X0 := superpose eq6 eq9 -- superposition 9,6
  have eq14 (X0 X1 X2 X3 X4 : G) : (X0 ◇ (((X4 ◇ X4) ◇ X1) ◇ (((X3 ◇ X3) ◇ X0) ◇ (X1 ◇ X2)))) = X2 := superpose eq9 eq9 -- superposition 9,9
  have eq18 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ ((((X2 ◇ X2) ◇ X0) ◇ X3) ◇ X4)) ◇ X0) ◇ X3) = X4 := superpose eq9 eq6 -- superposition 6,9
  have eq47 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq6 eq13 -- superposition 13,6
  have eq54 (X0 X1 X2 X3 : G) : (((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3)) ◇ X2) = X3 := superpose eq13 eq9 -- superposition 9,13
  have eq79 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4)) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X7 ◇ X7) ◇ X0) ◇ (((X8 ◇ X8) ◇ X9) ◇ X0)))) ◇ X6) = X9 := superpose eq13 eq8 -- superposition 8,13
  have eq82 (X0 X1 X5 X6 X7 X8 X9 : G) : (((X1 ◇ X1) ◇ (((X5 ◇ X5) ◇ X6) ◇ (((X7 ◇ X7) ◇ X0) ◇ (((X8 ◇ X8) ◇ X9) ◇ X0)))) ◇ X6) = X9 := superpose eq13 eq79 -- forward demodulation 79,13
  have eq95 (X0 X7 X8 X9 : G) : (((X7 ◇ X7) ◇ X0) ◇ (((X8 ◇ X8) ◇ X9) ◇ X0)) = X9 := superpose eq54 eq82 -- forward demodulation 82,54
  have eq110 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ X6)) ◇ X6) = (X1 ◇ (((X2 ◇ X2) ◇ X0) ◇ (((X3 ◇ X3) ◇ X1) ◇ X0))) := superpose eq13 eq14 -- superposition 14,13
  have eq115 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ ((X4 ◇ X4) ◇ X5))) ◇ ((X0 ◇ X0) ◇ X1))) = X5 := superpose eq13 eq14 -- superposition 14,13
  have eq118 (X0 X3 X4 : G) : ((X0 ◇ X0) ◇ ((X3 ◇ X3) ◇ X4)) = X4 := superpose eq14 eq8 -- superposition 8,14
  have eq147 (X0 X1 X4 X5 : G) : (X1 ◇ (((X4 ◇ X4) ◇ X5) ◇ ((X0 ◇ X0) ◇ X1))) = X5 := superpose eq118 eq115 -- forward demodulation 115,118
  have eq149 (X1 X4 X5 X6 : G) : (X1 ◇ X1) = (((X4 ◇ X4) ◇ ((X5 ◇ X5) ◇ X6)) ◇ X6) := superpose eq95 eq110 -- forward demodulation 110,95
  have eq156 (X1 X6 : G) : (X1 ◇ X1) = (X6 ◇ X6) := superpose eq118 eq149 -- forward demodulation 149,118
  have eq170 (X0 X1 X2 X3 X4 : G) : ((((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X4)) ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1) = X4 := superpose eq47 eq6 -- superposition 6,47
  have eq217 (X0 X1 X4 : G) : ((X4 ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1) = X4 := superpose eq118 eq170 -- forward demodulation 170,118
  have eq248 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = ((X0 ◇ (X3 ◇ X3)) ◇ X2) := superpose eq9 eq18 -- superposition 18,9
  have eq285 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ X2) := superpose eq47 eq248 -- forward demodulation 248,47
  have eq374 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq156 eq7 -- superposition 7,156
  have eq601 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((((X0 ◇ X0) ◇ sK1) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2)) ◇ ((((X0 ◇ X0) ◇ sK1) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq18 eq374 -- superposition 374,18
  have eq602 (X0 : G) : sK0 ≠ (sK1 ◇ (((((((X0 ◇ X0) ◇ sK1) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq285 eq601 -- forward demodulation 601,285
  have eq803 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X1 ◇ X1) ◇ sK1) ◇ sK2))) := superpose eq156 eq602 -- superposition 602,156
  have eq874 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0)) ◇ X4)) = ((X4 ◇ X5) ◇ (X0 ◇ X5)) := superpose eq9 eq12 -- superposition 12,9
  have eq1194 (X0 X2 X3 X4 X5 : G) : ((X4 ◇ X5) ◇ (X0 ◇ X5)) = (X4 ◇ ((X2 ◇ X2) ◇ ((X3 ◇ X3) ◇ X0))) := superpose eq285 eq874 -- forward demodulation 874,285
  have eq1334 (X0 X4 X5 : G) : (X4 ◇ X0) = ((X4 ◇ X5) ◇ (X0 ◇ X5)) := superpose eq118 eq1194 -- forward demodulation 1194,118
  have eq1486 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ ((((X3 ◇ X3) ◇ sK0) ◇ sK2) ◇ (((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2) ◇ sK1) ◇ sK2))) := superpose eq13 eq803 -- superposition 803,13
  have eq1491 (X0 X1 X2 X3 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ ((((X0 ◇ X0) ◇ ((X1 ◇ X1) ◇ X2)) ◇ X2) ◇ sK1))) := superpose eq1334 eq1486 -- forward demodulation 1486,1334
  have eq1497 (X0 X3 : G) : sK0 ≠ (sK1 ◇ (((X3 ◇ X3) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq217 eq1491 -- forward demodulation 1491,217
  subsumption eq1497 eq147

theorem Equation42323216_implies_Equation157258961 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation157258961 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation163863870 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation163863870 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation163867138_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation163867138 G) : Equation42323216 G := by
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
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X1 ◇ X2) ◇ X3) ◇ X0)) ◇ (X2 ◇ X1)) ◇ X3) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 8
  have eq9 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq8 ..) -- reorient equations 8
  have eq10 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 10
  have eq11 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 12
  have eq13 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 14
  have eq15 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 16
  have eq17 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 18
  have eq19 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 20
  have eq21 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sK0 ≠ sKf9 := mod_symm eq7 -- definition folding 7,21,19,17,15,9,13,11,9
  have eq27 (X0 X1 : G) : ((((sKf3 ◇ sKf3) ◇ ((sKf4 ◇ X0) ◇ X1)) ◇ (sK0 ◇ sKf3)) ◇ X0) = X1 := superpose eq11 eq6 -- superposition 6,11
  have eq28 (X0 X1 : G) : ((((sKf3 ◇ sKf3) ◇ ((sKf6 ◇ X0) ◇ X1)) ◇ (sK1 ◇ sKf3)) ◇ X0) = X1 := superpose eq15 eq6 -- superposition 6,15
  have eq33 (X0 X1 X2 X3 : G) : (((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0) ◇ ((((X1 ◇ X2) ◇ X3) ◇ X0) ◇ (X1 ◇ X1))) ◇ (X2 ◇ X1)) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq35 (X0 X1 : G) : (((sKf3 ◇ ((sKf3 ◇ X0) ◇ X1)) ◇ sKf3) ◇ X0) = X1 := superpose eq9 eq6 -- superposition 6,9
  have eq41 (X0 X1 : G) : ((((sK2 ◇ sK2) ◇ (((sK2 ◇ sKf6) ◇ X0) ◇ X1)) ◇ sKf7) ◇ X0) = X1 := superpose eq17 eq6 -- superposition 6,17
  have eq44 (X0 : G) : (((sKf3 ◇ (sKf4 ◇ X0)) ◇ sKf3) ◇ sK0) = X0 := superpose eq11 eq35 -- superposition 35,11
  have eq45 (X0 : G) : (((sKf3 ◇ (sKf6 ◇ X0)) ◇ sKf3) ◇ sK1) = X0 := superpose eq15 eq35 -- superposition 35,15
  have eq47 (X0 X1 : G) : ((((sKf3 ◇ sKf3) ◇ X0) ◇ (((sKf3 ◇ X1) ◇ X0) ◇ sKf3)) ◇ sKf3) = X1 := superpose eq35 eq6 -- superposition 6,35
  have eq52 (X0 : G) : sK0 = ((((sKf3 ◇ sKf3) ◇ X0) ◇ ((sKf4 ◇ X0) ◇ sKf3)) ◇ sKf3) := superpose eq44 eq6 -- superposition 6,44
  have eq59 : sK2 = (((sKf3 ◇ sKf7) ◇ sKf3) ◇ sK1) := superpose eq17 eq45 -- superposition 45,17
  have eq61 (X0 : G) : sK1 = ((((sKf3 ◇ sKf3) ◇ X0) ◇ ((sKf6 ◇ X0) ◇ sKf3)) ◇ sKf3) := superpose eq45 eq6 -- superposition 6,45
  have eq112 (X0 : G) : ((((sKf3 ◇ sKf3) ◇ (sKf5 ◇ X0)) ◇ (sK0 ◇ sKf3)) ◇ sK2) = X0 := superpose eq13 eq27 -- superposition 27,13
  have eq118 : sKf7 = ((((sKf3 ◇ sKf3) ◇ sKf8) ◇ (sK0 ◇ sKf3)) ◇ sK2) := superpose eq19 eq112 -- superposition 112,19
  have eq184 (X0 : G) : ((sKf3 ◇ sKf3) ◇ X0) = ((((sKf3 ◇ sKf3) ◇ sKf3) ◇ X0) ◇ sKf3) := superpose eq35 eq47 -- superposition 47,35
  have eq196 : sK0 = ((sKf3 ◇ sKf3) ◇ ((sKf4 ◇ sKf3) ◇ sKf3)) := superpose eq184 eq52 -- superposition 52,184
  have eq197 : sK1 = ((sKf3 ◇ sKf3) ◇ ((sKf6 ◇ sKf3) ◇ sKf3)) := superpose eq184 eq61 -- superposition 61,184
  have eq198 (X0 : G) : ((sKf3 ◇ sKf3) ◇ (((sKf3 ◇ X0) ◇ sKf3) ◇ sKf3)) = X0 := superpose eq184 eq47 -- superposition 47,184
  have eq219 : sKf3 = ((sK1 ◇ (sK1 ◇ sKf3)) ◇ sKf3) := superpose eq197 eq47 -- superposition 47,197
  have eq235 (X0 : G) : sKf3 = ((X0 ◇ (X0 ◇ sKf3)) ◇ sKf3) := superpose eq198 eq47 -- superposition 47,198
  have eq262 : sKf3 = (((sK1 ◇ (sK1 ◇ sKf3)) ◇ sKf3) ◇ sKf3) := superpose eq219 eq235 -- superposition 235,219
  have eq290 : sKf3 = (sKf3 ◇ sKf3) := superpose eq219 eq262 -- forward demodulation 262,219
  have eq303 (X0 : G) : (sKf3 ◇ X0) = (((sKf3 ◇ sKf3) ◇ X0) ◇ sKf3) := superpose eq290 eq184 -- superposition 184,290
  have eq304 : sK0 = (sKf3 ◇ ((sKf4 ◇ sKf3) ◇ sKf3)) := superpose eq290 eq196 -- superposition 196,290
  have eq305 : sK1 = (sKf3 ◇ ((sKf6 ◇ sKf3) ◇ sKf3)) := superpose eq290 eq197 -- superposition 197,290
  have eq316 (X0 : G) : (sKf3 ◇ X0) = ((sKf3 ◇ X0) ◇ sKf3) := superpose eq290 eq303 -- forward demodulation 303,290
  have eq336 : sK0 = (sK0 ◇ sKf3) := superpose eq304 eq316 -- superposition 316,304
  have eq337 : sK1 = (sK1 ◇ sKf3) := superpose eq305 eq316 -- superposition 316,305
  have eq338 : sKf4 = (sKf4 ◇ sKf3) := superpose eq11 eq316 -- superposition 316,11
  have eq339 : sKf6 = (sKf6 ◇ sKf3) := superpose eq15 eq316 -- superposition 316,15
  have eq342 (X0 : G) : ((sKf3 ◇ sKf3) ◇ ((sKf3 ◇ X0) ◇ sKf3)) = X0 := superpose eq316 eq198 -- superposition 198,316
  have eq344 (X0 : G) : ((sKf3 ◇ (sKf4 ◇ X0)) ◇ sK0) = X0 := superpose eq316 eq44 -- superposition 44,316
  have eq348 : sK2 = ((sKf3 ◇ sKf7) ◇ sK1) := superpose eq316 eq59 -- superposition 59,316
  have eq365 (X0 : G) : ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ X0)) = X0 := superpose eq316 eq342 -- forward demodulation 342,316
  have eq368 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq290 eq365 -- forward demodulation 365,290
  have eq403 (X0 : G) : ((((sKf3 ◇ sKf3) ◇ (sKf4 ◇ X0)) ◇ (sK0 ◇ sKf3)) ◇ sKf3) = X0 := superpose eq338 eq27 -- superposition 27,338
  have eq412 (X0 : G) : ((((sKf3 ◇ sKf3) ◇ (sKf4 ◇ X0)) ◇ sK0) ◇ sKf3) = X0 := superpose eq336 eq403 -- forward demodulation 403,336
  have eq416 (X0 : G) : (((sKf3 ◇ (sKf4 ◇ X0)) ◇ sK0) ◇ sKf3) = X0 := superpose eq290 eq412 -- forward demodulation 412,290
  have eq419 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq344 eq416 -- forward demodulation 416,344
  have eq420 : sK1 = (sKf3 ◇ (sKf6 ◇ sKf3)) := superpose eq339 eq305 -- superposition 305,339
  have eq425 : sKf3 = ((sKf6 ◇ sKf6) ◇ sKf3) := superpose eq339 eq235 -- superposition 235,339
  have eq429 : sKf3 = (sKf6 ◇ sKf6) := superpose eq419 eq425 -- forward demodulation 425,419
  have eq434 : sK1 = (sKf3 ◇ sKf6) := superpose eq339 eq420 -- forward demodulation 420,339
  have eq484 (X0 : G) : sKf3 = (X0 ◇ (X0 ◇ sKf3)) := superpose eq419 eq235 -- superposition 235,419
  have eq668 (X0 : G) : sKf3 = (X0 ◇ X0) := superpose eq419 eq484 -- forward demodulation 484,419
  have eq750 (X0 : G) : ((((sKf3 ◇ sKf3) ◇ (sKf3 ◇ X0)) ◇ (sK1 ◇ sKf3)) ◇ sKf6) = X0 := superpose eq429 eq28 -- superposition 28,429
  have eq758 (X0 : G) : ((((sKf3 ◇ sKf3) ◇ (sKf3 ◇ X0)) ◇ sK1) ◇ sKf6) = X0 := superpose eq337 eq750 -- forward demodulation 750,337
  have eq761 (X0 : G) : (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sK1) ◇ sKf6) = X0 := superpose eq290 eq758 -- forward demodulation 758,290
  have eq763 (X0 : G) : ((X0 ◇ sK1) ◇ sKf6) = X0 := superpose eq368 eq761 -- forward demodulation 761,368
  have eq805 (X0 : G) : ((sK2 ◇ sKf6) ◇ X0) = ((((sK2 ◇ sK2) ◇ sKf3) ◇ sKf7) ◇ X0) := superpose eq668 eq41 -- superposition 41,668
  have eq819 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ X2) = ((((X0 ◇ X0) ◇ sKf3) ◇ (X1 ◇ X0)) ◇ X2) := superpose eq668 eq6 -- superposition 6,668
  have eq877 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ X2) = (((X0 ◇ X0) ◇ (X1 ◇ X0)) ◇ X2) := superpose eq419 eq819 -- forward demodulation 819,419
  have eq891 (X0 : G) : ((sK2 ◇ sKf6) ◇ X0) = (((sK2 ◇ sK2) ◇ sKf7) ◇ X0) := superpose eq419 eq805 -- forward demodulation 805,419
  have eq917 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ X2) = ((sKf3 ◇ (X1 ◇ X0)) ◇ X2) := superpose eq668 eq877 -- forward demodulation 877,668
  have eq927 (X0 : G) : ((sK2 ◇ sKf6) ◇ X0) = ((sKf3 ◇ sKf7) ◇ X0) := superpose eq668 eq891 -- forward demodulation 891,668
  have eq1165 (X0 : G) : (((sK2 ◇ sK2) ◇ (((sK2 ◇ sKf6) ◇ sK1) ◇ X0)) ◇ sKf7) = (X0 ◇ sKf6) := superpose eq41 eq763 -- superposition 763,41
  have eq1221 (X0 : G) : (X0 ◇ sKf6) = (((sK2 ◇ sK2) ◇ (((sKf3 ◇ sKf7) ◇ sK1) ◇ X0)) ◇ sKf7) := superpose eq927 eq1165 -- forward demodulation 1165,927
  have eq1254 (X0 : G) : (X0 ◇ sKf6) = (((sK2 ◇ sK2) ◇ (sK2 ◇ X0)) ◇ sKf7) := superpose eq348 eq1221 -- forward demodulation 1221,348
  have eq1271 (X0 : G) : (X0 ◇ sKf6) = ((sKf3 ◇ (sK2 ◇ X0)) ◇ sKf7) := superpose eq668 eq1254 -- forward demodulation 1254,668
  have eq1279 (X0 : G) : (X0 ◇ sKf6) = ((X0 ◇ sK2) ◇ sKf7) := superpose eq917 eq1271 -- forward demodulation 1271,917
  have eq1427 : (sK0 ◇ sKf3) = ((((((sKf3 ◇ sKf3) ◇ (sKf3 ◇ sKf3)) ◇ ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ sKf3))) ◇ sK2) ◇ (sKf7 ◇ ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ sKf3)))) ◇ (sKf8 ◇ (sKf3 ◇ sKf3))) := superpose eq118 eq33 -- superposition 33,118
  have eq1601 : (sK0 ◇ sKf3) = (((((sKf3 ◇ sKf3) ◇ (sKf3 ◇ sKf3)) ◇ sK2) ◇ (sKf7 ◇ (sKf3 ◇ sKf3))) ◇ (sKf8 ◇ sKf3)) := superpose eq290 eq1427 -- forward demodulation 1427,290
  have eq1814 : (sK0 ◇ sKf3) = (((((sKf3 ◇ sKf3) ◇ (sKf3 ◇ sKf3)) ◇ sK2) ◇ (sKf7 ◇ (sKf3 ◇ sKf3))) ◇ sKf8) := superpose eq419 eq1601 -- forward demodulation 1601,419
  have eq2026 : (sK0 ◇ sKf3) = ((((sKf3 ◇ sKf3) ◇ sK2) ◇ (sKf7 ◇ sKf3)) ◇ sKf8) := superpose eq290 eq1814 -- forward demodulation 1814,290
  have eq2230 : (sK0 ◇ sKf3) = ((((sKf3 ◇ sKf3) ◇ sK2) ◇ sKf7) ◇ sKf8) := superpose eq419 eq2026 -- forward demodulation 2026,419
  have eq2415 : (sK0 ◇ sKf3) = (((sKf3 ◇ sKf3) ◇ sKf6) ◇ sKf8) := superpose eq1279 eq2230 -- forward demodulation 2230,1279
  have eq2576 : (sK0 ◇ sKf3) = ((sKf3 ◇ sKf6) ◇ sKf8) := superpose eq290 eq2415 -- forward demodulation 2415,290
  have eq2700 : (sK1 ◇ sKf8) = (sK0 ◇ sKf3) := superpose eq434 eq2576 -- forward demodulation 2576,434
  have eq2778 : sK0 = (sK1 ◇ sKf8) := superpose eq336 eq2700 -- forward demodulation 2700,336
  have eq2822 : sK0 = sKf9 := superpose eq2778 eq21 -- superposition 21,2778
  subsumption eq2822 eq22

theorem Equation42323216_implies_Equation163867138 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation163867138 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation163869006 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation163869006 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation163870947_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation163870947 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X0)) ◇ (X1 ◇ X2)) ◇ X3) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X4) ◇ X5)) ◇ (X1 ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X2) ◇ X1) ◇ X0)) ◇ (X2 ◇ X3)))) ◇ X4) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 : G) : (((((X1 ◇ X2) ◇ (X1 ◇ X2)) ◇ (X0 ◇ X4)) ◇ ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ X0)))) ◇ X3) = X4 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 : G) : (((((((X1 ◇ X2) ◇ X3) ◇ X0) ◇ (((X1 ◇ X2) ◇ X3) ◇ X0)) ◇ X0) ◇ ((((X1 ◇ X2) ◇ X3) ◇ X0) ◇ (X2 ◇ X2))) ◇ (X2 ◇ X1)) = X3 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X5)) ◇ (X1 ◇ (((X6 ◇ X6) ◇ (((X7 ◇ X6) ◇ X1) ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X2) ◇ X4) ◇ X0)) ◇ (X2 ◇ X3)))) ◇ (X6 ◇ X7)))) ◇ X4) = X5 := superpose eq6 eq8 -- superposition 8,6
  have eq24 (X0 X1 X2 X3 X4 X5 : G) : ((((((X1 ◇ X2) ◇ X0) ◇ ((X1 ◇ X2) ◇ X0)) ◇ X0) ◇ (((X1 ◇ X2) ◇ X0) ◇ (X3 ◇ X3))) ◇ (X3 ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X4) ◇ X3) ◇ X1)) ◇ (X4 ◇ X5)))) = X2 := superpose eq8 eq6 -- superposition 6,8
  have eq48 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ (((X6 ◇ X6) ◇ (((X7 ◇ X6) ◇ X1) ◇ (((X2 ◇ X3) ◇ (X2 ◇ X3)) ◇ (X4 ◇ X0)))) ◇ (X6 ◇ X7)))) ◇ ((X2 ◇ X3) ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X2) ◇ X5) ◇ X4)))) = X5 := superpose eq9 eq8 -- superposition 8,9
  have eq64 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ (((X4 ◇ X4) ◇ (((X5 ◇ X4) ◇ X1) ◇ X2)) ◇ (X4 ◇ X5))) = ((((X0 ◇ X0) ◇ X3) ◇ (X0 ◇ (((X2 ◇ X3) ◇ X0) ◇ ((X2 ◇ X3) ◇ X0)))) ◇ (((X2 ◇ X3) ◇ X0) ◇ (X1 ◇ X1))) := superpose eq8 eq10 -- superposition 10,8
  have eq65 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X4) ◇ X3))) = ((((X0 ◇ X0) ◇ X4) ◇ (X0 ◇ ((X3 ◇ X0) ◇ (X3 ◇ X0)))) ◇ ((X3 ◇ X0) ◇ ((X1 ◇ X2) ◇ (X1 ◇ X2)))) := superpose eq9 eq10 -- superposition 10,9
  have eq76 (X0 X1 X2 X3 : G) : (X3 ◇ X2) = ((((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ ((((X2 ◇ X3) ◇ X0) ◇ X1) ◇ (((X2 ◇ X3) ◇ X0) ◇ X1)))) ◇ ((((X2 ◇ X3) ◇ X0) ◇ X1) ◇ (X3 ◇ X3))) := superpose eq10 eq6 -- superposition 6,10
  have eq1281 (X0 X1 X2 X3 : G) : ((X0 ◇ X1) ◇ X3) = ((X0 ◇ X1) ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X0) ◇ X2) ◇ ((X3 ◇ (X0 ◇ X1)) ◇ X2)))) := superpose eq65 eq76 -- superposition 76,65
  have eq1702 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X0) ◇ X3) ◇ ((X2 ◇ (X0 ◇ X1)) ◇ X3))) = (((((((X0 ◇ X1) ◇ X2) ◇ X4) ◇ (((X0 ◇ X1) ◇ X2) ◇ X4)) ◇ X4) ◇ ((((X0 ◇ X1) ◇ X2) ◇ X4) ◇ (X5 ◇ X5))) ◇ (X5 ◇ (((X6 ◇ X6) ◇ (((X7 ◇ X6) ◇ X5) ◇ (X0 ◇ X1))) ◇ (X6 ◇ X7)))) := superpose eq1281 eq24 -- superposition 24,1281
  have eq1722 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (((X1 ◇ X0) ◇ X3) ◇ ((X2 ◇ (X0 ◇ X1)) ◇ X3))) = X2 := superpose eq24 eq1702 -- forward demodulation 1702,24
  have eq2579 (X0 X1 X2 X3 : G) : (X0 ◇ X3) = (X0 ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X0) ◇ (X3 ◇ X0))) ◇ (X1 ◇ X2))) := superpose eq64 eq76 -- superposition 76,64
  have eq2756 (X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 : G) : (((X3 ◇ X3) ◇ (((X4 ◇ X3) ◇ X0) ◇ (X1 ◇ X0))) ◇ (X3 ◇ X4)) = ((((X2 ◇ X2) ◇ (X0 ◇ X1)) ◇ (X2 ◇ (((X5 ◇ X5) ◇ (((X6 ◇ X5) ◇ X2) ◇ (((X7 ◇ X7) ◇ (((X8 ◇ X7) ◇ X9) ◇ X0)) ◇ (X7 ◇ X8)))) ◇ (X5 ◇ X6)))) ◇ X9) := superpose eq2579 eq12 -- superposition 12,2579
  have eq2773 (X0 X1 X3 X4 : G) : (((X3 ◇ X3) ◇ (((X4 ◇ X3) ◇ X0) ◇ (X1 ◇ X0))) ◇ (X3 ◇ X4)) = X1 := superpose eq12 eq2756 -- forward demodulation 2756,12
  have eq3184 (X0 X1 X2 X3 : G) : (X1 ◇ X2) = ((((X1 ◇ X1) ◇ X0) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3))) := superpose eq2773 eq6 -- superposition 6,2773
  have eq3521 (X0 X1 : G) : ((X1 ◇ X0) ◇ X0) = (((X0 ◇ X0) ◇ (X0 ◇ X1)) ◇ (X0 ◇ (X0 ◇ X0))) := superpose eq3184 eq2773 -- superposition 2773,3184
  have eq3796 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (((X2 ◇ X2) ◇ (((X3 ◇ X2) ◇ X1) ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ (X1 ◇ X1))))) ◇ (X2 ◇ X3)) := superpose eq48 eq9 -- superposition 9,48
  have eq3911 (X0 X1 X2 X3 : G) : (X0 ◇ X0) = (((X2 ◇ X2) ◇ (((X3 ◇ X2) ◇ X1) ◇ ((X1 ◇ X1) ◇ X1))) ◇ (X2 ◇ X3)) := superpose eq3521 eq3796 -- forward demodulation 3796,3521
  have eq3913 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := superpose eq2773 eq3911 -- forward demodulation 3911,2773
  have eq4120 (X0 X1 X2 : G) : (X2 ◇ X1) = (((X1 ◇ X1) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X2)) := superpose eq3913 eq2773 -- superposition 2773,3913
  have eq4202 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq3913 eq7 -- superposition 7,3913
  have eq4241 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = ((((X0 ◇ X0) ◇ X3) ◇ (X0 ◇ X0)) ◇ (((X2 ◇ X1) ◇ X4) ◇ (X3 ◇ X4))) := superpose eq3913 eq3184 -- superposition 3184,3913
  have eq5183 (X0 X1 X2 : G) : (X1 ◇ X2) = ((X0 ◇ X0) ◇ (X2 ◇ X1)) := superpose eq3913 eq4120 -- superposition 4120,3913
  have eq5255 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) = (((((X1 ◇ X0) ◇ (X1 ◇ X0)) ◇ X3) ◇ ((X1 ◇ X0) ◇ (X1 ◇ X0))) ◇ (((X0 ◇ X1) ◇ X4) ◇ (X3 ◇ X4))) := superpose eq4120 eq3184 -- superposition 3184,4120
  have eq5257 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ ((X1 ◇ X1) ◇ (X2 ◇ X2))) := superpose eq4241 eq5255 -- forward demodulation 5255,4241
  have eq5271 (X0 X1 X2 : G) : (X1 ◇ X0) = ((X1 ◇ X0) ◇ (X2 ◇ X2)) := superpose eq5183 eq5257 -- forward demodulation 5257,5183
  have eq5754 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ ((X0 ◇ X1) ◇ X2)) ◇ (X1 ◇ X0)) = X2 := superpose eq5183 eq2773 -- superposition 2773,5183
  have eq5776 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = ((((((X0 ◇ X1) ◇ X3) ◇ ((X0 ◇ X1) ◇ X3)) ◇ X3) ◇ (((X0 ◇ X1) ◇ X3) ◇ (X2 ◇ X2))) ◇ (X2 ◇ X2)) := superpose eq5183 eq10 -- superposition 10,5183
  have eq5874 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (((((X0 ◇ X1) ◇ X3) ◇ ((X0 ◇ X1) ◇ X3)) ◇ X3) ◇ (((X0 ◇ X1) ◇ X3) ◇ (X2 ◇ X2))) := superpose eq5271 eq5776 -- forward demodulation 5776,5271
  have eq5892 (X0 X1 X2 : G) : ((X2 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X0)) = X2 := superpose eq5183 eq5754 -- forward demodulation 5754,5183
  have eq5933 (X0 X1 X3 : G) : (X1 ◇ X0) = (((((X0 ◇ X1) ◇ X3) ◇ ((X0 ◇ X1) ◇ X3)) ◇ X3) ◇ ((X0 ◇ X1) ◇ X3)) := superpose eq5271 eq5874 -- forward demodulation 5874,5271
  have eq6432 (X0 X1 X2 : G) : (((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) ◇ X1) = X2 := superpose eq5271 eq6 -- superposition 6,5271
  have eq6434 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ (((X0 ◇ X0) ◇ X1) ◇ (X2 ◇ X1))) = X2 := superpose eq5271 eq2773 -- superposition 2773,5271
  have eq6439 (X0 X1 X2 : G) : ((((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) ◇ X2) ◇ ((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ (X0 ◇ X0))) = X1 := superpose eq5271 eq10 -- superposition 10,5271
  have eq6539 (X0 X1 X2 : G) : ((((((X0 ◇ X0) ◇ X1) ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) ◇ X2) ◇ (((X0 ◇ X0) ◇ X1) ◇ X2)) = X1 := superpose eq5271 eq6439 -- forward demodulation 6439,5271
  have eq6542 (X0 X1 X2 : G) : ((X2 ◇ X1) ◇ ((X0 ◇ X0) ◇ X1)) = X2 := superpose eq5183 eq6434 -- forward demodulation 6434,5183
  have eq6544 (X0 X1 X2 : G) : ((X2 ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1) = X2 := superpose eq5183 eq6432 -- forward demodulation 6432,5183
  have eq6581 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq5933 eq6539 -- forward demodulation 6539,5933
  have eq7876 (X0 X1 X2 X3 : G) : (X0 ◇ (X2 ◇ X1)) = ((X1 ◇ X1) ◇ (((X2 ◇ X1) ◇ X3) ◇ (X0 ◇ X3))) := superpose eq5892 eq1722 -- superposition 1722,5892
  have eq7902 (X0 X1 X2 X3 : G) : (X0 ◇ (X2 ◇ X1)) = ((X0 ◇ X3) ◇ ((X2 ◇ X1) ◇ X3)) := superpose eq5183 eq7876 -- forward demodulation 7876,5183
  have eq8518 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = ((((X1 ◇ X1) ◇ (X0 ◇ X3)) ◇ (X1 ◇ X1)) ◇ (((X2 ◇ X1) ◇ ((X4 ◇ X4) ◇ X3)) ◇ X0)) := superpose eq6542 eq3184 -- superposition 3184,6542
  have eq8526 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = (((X1 ◇ X1) ◇ (X0 ◇ X3)) ◇ (((X2 ◇ X1) ◇ ((X4 ◇ X4) ◇ X3)) ◇ X0)) := superpose eq5271 eq8518 -- forward demodulation 8518,5271
  have eq8576 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X2) = ((X3 ◇ X0) ◇ (((X2 ◇ X1) ◇ ((X4 ◇ X4) ◇ X3)) ◇ X0)) := superpose eq5183 eq8526 -- forward demodulation 8526,5183
  have eq8598 (X1 X2 X3 X4 : G) : (X1 ◇ X2) = (X3 ◇ ((X2 ◇ X1) ◇ ((X4 ◇ X4) ◇ X3))) := superpose eq7902 eq8576 -- forward demodulation 8576,7902
  have eq9104 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq6544 eq4202 -- superposition 4202,6544
  have eq9130 (X0 : G) : sK0 ≠ (sK1 ◇ (((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq7902 eq9104 -- forward demodulation 9104,7902
  have eq9169 (X0 : G) : sK0 ≠ (sK0 ◇ (((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1))) := superpose eq8598 eq9130 -- forward demodulation 9130,8598
  subsumption eq9169 eq6581

theorem Equation42323216_implies_Equation163870947 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation163870947 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation163875310 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation163875310 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation163876945_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation163876945 G) : Equation42323216 G := by
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq6 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X4) ◇ X0)) ◇ (X3 ◇ X2)) ◇ X4) = X0 := mod_symm (h ..)
  have eq7 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq8 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ ((X0 ◇ X6) ◇ X7)) ◇ (X5 ◇ (((X2 ◇ X2) ◇ (((X3 ◇ X4) ◇ X5) ◇ X0)) ◇ (X4 ◇ X3)))) ◇ X6) = X7 := superpose eq6 eq6 -- superposition 6,6
  have eq9 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X1 ◇ X1) ◇ (X0 ◇ X6)) ◇ ((X4 ◇ X3) ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X4) ◇ X5) ◇ X0)))) ◇ X5) = X6 := superpose eq6 eq6 -- superposition 6,6
  have eq10 (X0 X1 X2 X3 X4 X5 : G) : ((((X1 ◇ X1) ◇ X0) ◇ ((((X3 ◇ X4) ◇ X5) ◇ X0) ◇ (X2 ◇ X2))) ◇ (X4 ◇ X3)) = X5 := superpose eq6 eq6 -- superposition 6,6
  have eq11 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ (((X3 ◇ X3) ◇ (((X4 ◇ X5) ◇ X2) ◇ X0)) ◇ (X5 ◇ X4))) ◇ X6) ◇ X7)) ◇ X0) ◇ X6) = X7 := superpose eq6 eq6 -- superposition 6,6
  have eq12 (X0 X1 X2 X3 : G) : (((X0 ◇ ((X1 ◇ X2) ◇ X3)) ◇ (X2 ◇ X1)) ◇ X3) = X0 := superpose eq6 eq6 -- superposition 6,6
  have eq22 (X0 X1 X2 X3 : G) : (X0 ◇ X1) = (X0 ◇ ((X1 ◇ (X2 ◇ X3)) ◇ (X3 ◇ X2))) := superpose eq12 eq12 -- superposition 12,12
  have eq24 (X0 X1 X2 X3 X4 : G) : ((((X1 ◇ X1) ◇ X0) ◇ (((X2 ◇ X3) ◇ X4) ◇ X0)) ◇ (X3 ◇ X2)) = X4 := superpose eq12 eq6 -- superposition 6,12
  have eq44 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ ((X0 ◇ ((X4 ◇ X5) ◇ X3)) ◇ (X5 ◇ X4))) ◇ X6) ◇ X2) ◇ (X7 ◇ X7))) ◇ X0) = X6 := superpose eq12 eq10 -- superposition 10,12
  have eq50 (X0 X1 X2 X3 X4 X5 X6 : G) : (((X1 ◇ X1) ◇ X2) ◇ ((((X3 ◇ (X4 ◇ X5)) ◇ X0) ◇ X2) ◇ (X6 ◇ X6))) = ((X0 ◇ (X5 ◇ X4)) ◇ X3) := superpose eq10 eq12 -- superposition 12,10
  have eq56 (X0 X3 X4 X5 X6 : G) : (((X6 ◇ ((X5 ◇ X4) ◇ (X0 ◇ ((X4 ◇ X5) ◇ X3)))) ◇ X3) ◇ X0) = X6 := superpose eq50 eq44 -- forward demodulation 44,50
  have eq63 (X0 X1 X2 X3 X4 X5 : G) : (X1 ◇ ((X0 ◇ ((X2 ◇ X3) ◇ (X4 ◇ X5))) ◇ (X3 ◇ X2))) = (X1 ◇ (X0 ◇ (X5 ◇ X4))) := superpose eq12 eq22 -- superposition 22,12
  have eq70 (X0 X1 X2 X3 X4 : G) : (X1 ◇ X0) = (X1 ◇ ((X2 ◇ X2) ◇ (((X3 ◇ X4) ◇ (X3 ◇ X4)) ◇ X0))) := superpose eq6 eq22 -- superposition 22,6
  have eq71 (X0 X1 X2 X3 : G) : (X1 ◇ X0) = (X1 ◇ (X0 ◇ ((X2 ◇ X3) ◇ (X2 ◇ X3)))) := superpose eq12 eq22 -- superposition 22,12
  have eq83 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X2 ◇ (X5 ◇ X6)) ◇ (X6 ◇ X5)) = ((((X3 ◇ X3) ◇ X4) ◇ ((((X0 ◇ X1) ◇ X2) ◇ X4) ◇ (X7 ◇ X7))) ◇ (X1 ◇ X0)) := superpose eq22 eq10 -- superposition 10,22
  have eq102 (X2 X5 X6 : G) : ((X2 ◇ (X5 ◇ X6)) ◇ (X6 ◇ X5)) = X2 := superpose eq10 eq83 -- forward demodulation 83,10
  have eq154 (X0 X1 X2 X3 X4 X5 : G) : ((X1 ◇ X1) ◇ (X2 ◇ X0)) = (X0 ◇ ((X5 ◇ X5) ◇ (((X4 ◇ X3) ◇ (X4 ◇ X3)) ◇ X2))) := superpose eq9 eq12 -- superposition 12,9
  have eq173 (X0 X1 X2 : G) : (X0 ◇ X2) = ((X1 ◇ X1) ◇ (X2 ◇ X0)) := superpose eq70 eq154 -- forward demodulation 154,70
  have eq205 (X0 X1 X2 X3 : G) : (X0 ◇ X1) = (((X2 ◇ X2) ◇ (X1 ◇ X0)) ◇ (X3 ◇ X3)) := superpose eq173 eq9 -- superposition 9,173
  have eq215 (X0 X1 X2 X3 : G) : (X3 ◇ X3) = (((X0 ◇ (X1 ◇ X2)) ◇ (X2 ◇ X1)) ◇ X0) := superpose eq173 eq12 -- superposition 12,173
  have eq233 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X3) = (X2 ◇ ((X3 ◇ ((X1 ◇ X0) ◇ (X4 ◇ X4))) ◇ (X0 ◇ X1))) := superpose eq173 eq22 -- superposition 22,173
  have eq234 (X2 X3 X4 : G) : (X2 ◇ X3) = (X2 ◇ (X3 ◇ (X4 ◇ X4))) := superpose eq63 eq233 -- forward demodulation 233,63
  have eq241 (X0 X3 : G) : (X0 ◇ X0) = (X3 ◇ X3) := superpose eq102 eq215 -- forward demodulation 215,102
  have eq245 (X0 X1 X3 : G) : (X0 ◇ X1) = ((X0 ◇ X1) ◇ (X3 ◇ X3)) := superpose eq173 eq205 -- forward demodulation 205,173
  have eq317 (X0 X1 X2 X3 X4 X5 X6 : G) : ((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X5)) ◇ ((X6 ◇ X6) ◇ ((X0 ◇ X1) ◇ (X0 ◇ X1)))) ◇ X4) = X5 := superpose eq8 eq8 -- superposition 8,8
  have eq423 (X2 X3 X4 X5 X6 : G) : ((((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X5)) ◇ (X6 ◇ X6)) ◇ X4) = X5 := superpose eq71 eq317 -- forward demodulation 317,71
  have eq503 (X2 X3 X4 X5 : G) : (((X2 ◇ X2) ◇ (((X3 ◇ X3) ◇ X4) ◇ X5)) ◇ X4) = X5 := superpose eq245 eq423 -- forward demodulation 423,245
  have eq555 (X3 X4 X5 : G) : ((X5 ◇ ((X3 ◇ X3) ◇ X4)) ◇ X4) = X5 := superpose eq173 eq503 -- forward demodulation 503,173
  have eq665 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq241 eq7 -- superposition 7,241
  have eq1272 (X0 X1 X2 X3 X4 : G) : ((X0 ◇ (X3 ◇ X2)) ◇ X4) = (X0 ◇ ((X1 ◇ X1) ◇ ((X2 ◇ X3) ◇ X4))) := superpose eq555 eq12 -- superposition 12,555
  have eq1276 (X0 X2 X3 X4 : G) : ((X0 ◇ (X3 ◇ X2)) ◇ X4) = (X0 ◇ (X4 ◇ (X2 ◇ X3))) := superpose eq173 eq1272 -- forward demodulation 1272,173
  have eq4375 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (((X0 ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X0) ◇ X4)) ◇ (X3 ◇ X2))) ◇ (((X5 ◇ X6) ◇ X7) ◇ X4)) ◇ (X6 ◇ X5)) = X7 := superpose eq11 eq24 -- superposition 24,11
  have eq4526 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : ((X0 ◇ (((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X0) ◇ X4)) ◇ (X3 ◇ X2))) ◇ ((X6 ◇ X5) ◇ (X4 ◇ ((X5 ◇ X6) ◇ X7)))) = X7 := superpose eq1276 eq4375 -- forward demodulation 4375,1276
  have eq4627 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ (((X6 ◇ X5) ◇ (X4 ◇ ((X5 ◇ X6) ◇ X7))) ◇ ((X3 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X0) ◇ X4))))) = X7 := superpose eq1276 eq4526 -- forward demodulation 4526,1276
  have eq4712 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ ((X6 ◇ X5) ◇ (((X3 ◇ X2) ◇ ((X1 ◇ X1) ◇ (((X2 ◇ X3) ◇ X0) ◇ X4))) ◇ (((X5 ◇ X6) ◇ X7) ◇ X4)))) = X7 := superpose eq1276 eq4627 -- forward demodulation 4627,1276
  have eq4778 (X0 X1 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ ((X6 ◇ X5) ◇ ((X3 ◇ X2) ◇ ((((X5 ◇ X6) ◇ X7) ◇ X4) ◇ ((((X2 ◇ X3) ◇ X0) ◇ X4) ◇ (X1 ◇ X1)))))) = X7 := superpose eq1276 eq4712 -- forward demodulation 4712,1276
  have eq4833 (X0 X2 X3 X4 X5 X6 X7 : G) : (X0 ◇ ((X6 ◇ X5) ◇ ((X3 ◇ X2) ◇ ((((X5 ◇ X6) ◇ X7) ◇ X4) ◇ (((X2 ◇ X3) ◇ X0) ◇ X4))))) = X7 := superpose eq234 eq4778 -- forward demodulation 4778,234
  have eq5152 (X0 X1 : G) : sK0 ≠ (sK1 ◇ (((X0 ◇ X1) ◇ (sK2 ◇ ((X1 ◇ X0) ◇ sK0))) ◇ (((((X0 ◇ X1) ◇ (sK2 ◇ ((X1 ◇ X0) ◇ sK0))) ◇ ((X0 ◇ X1) ◇ (sK2 ◇ ((X1 ◇ X0) ◇ sK0)))) ◇ sK1) ◇ sK2))) := superpose eq56 eq665 -- superposition 665,56
  have eq5253 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X1) ◇ ((((((X0 ◇ X1) ◇ (sK2 ◇ ((X1 ◇ X0) ◇ sK0))) ◇ ((X0 ◇ X1) ◇ (sK2 ◇ ((X1 ◇ X0) ◇ sK0)))) ◇ sK1) ◇ sK2) ◇ (((X1 ◇ X0) ◇ sK0) ◇ sK2)))) := superpose eq1276 eq5152 -- forward demodulation 5152,1276
  have eq5401 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X1) ◇ (((((X0 ◇ X1) ◇ (sK2 ◇ ((X1 ◇ X0) ◇ sK0))) ◇ (sK1 ◇ ((sK2 ◇ ((X1 ◇ X0) ◇ sK0)) ◇ (X0 ◇ X1)))) ◇ sK2) ◇ (((X1 ◇ X0) ◇ sK0) ◇ sK2)))) := superpose eq1276 eq5253 -- forward demodulation 5253,1276
  have eq5525 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X1) ◇ ((((X0 ◇ X1) ◇ (sK2 ◇ ((X1 ◇ X0) ◇ sK0))) ◇ (sK2 ◇ (((sK2 ◇ ((X1 ◇ X0) ◇ sK0)) ◇ (X0 ◇ X1)) ◇ sK1))) ◇ (((X1 ◇ X0) ◇ sK0) ◇ sK2)))) := superpose eq1276 eq5401 -- forward demodulation 5401,1276
  have eq5633 (X0 X1 : G) : sK0 ≠ (sK1 ◇ ((X0 ◇ X1) ◇ (((X0 ◇ X1) ◇ (sK2 ◇ ((X1 ◇ X0) ◇ sK0))) ◇ ((((X1 ◇ X0) ◇ sK0) ◇ sK2) ◇ ((((sK2 ◇ ((X1 ◇ X0) ◇ sK0)) ◇ (X0 ◇ X1)) ◇ sK1) ◇ sK2))))) := superpose eq1276 eq5525 -- forward demodulation 5525,1276
  subsumption eq5633 eq4833

theorem Equation42323216_implies_Equation163876945 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation163876945 G := by
  intro x y z w u
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation42323216_implies_Equation48273390 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation48273390 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation67953691_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation67953691 G) : Equation42323216 G := by
  have ontoSquare (y : G) : Function.Surjective (fun t => (y ◇ y) ◇ t) :=
    fun a => ⟨_, (h a y y).symm⟩
  have injSquare (y : G) : Function.Injective (fun t => (y ◇ y) ◇ t) :=
    Finite.injective_iff_surjective.mpr (ontoSquare y)
  have ontoRow (y : G) : Function.Surjective (y ◇ ·) := by
    intro a
    exact ⟨_, (injSquare y (h ((y ◇ y) ◇ a) y y)).symm⟩
  have h40 : Equation40 G := by
    intro a b
    let v := (a ◇ a) ◇ a
    obtain ⟨p, hp⟩ := ontoRow v a
    obtain ⟨q, hq⟩ := ontoRow v b
    have outer := (h v a p).symm.trans (h v a q)
    have inner := (Finite.injective_iff_surjective.mpr (ontoRow a)) (injSquare a outer)
    simpa only [v, hp, hq] using inner
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq7 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ X2) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)))) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq15 (X0 : G) : sK0 ≠ (sK1 ◇ ((((X0 ◇ X0) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq8 eq9 -- superposition 9,8
  have eq19 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ X2)))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq20 (X0 X1 X2 X3 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ (((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ ((X0 ◇ X3) ◇ (((X2 ◇ X2) ◇ X2) ◇ X3))))))) := superpose eq7 eq7 -- superposition 7,7
  have eq22 (X0 X1 X2 X3 : G) : ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X3) ◇ (((X0 ◇ X0) ◇ X1) ◇ X3)))) = X2 := superpose eq8 eq7 -- superposition 7,8
  have eq26 (X0 X1 : G) : ((X1 ◇ X1) ◇ X1) = ((X1 ◇ X1) ◇ (X1 ◇ (X0 ◇ X0))) := superpose eq8 eq7 -- superposition 7,8
  have eq28 (X0 X1 X2 : G) : ((X0 ◇ X0) ◇ X1) = ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X2))) := superpose eq8 eq26 -- superposition 26,8
  have eq162 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (X0 ◇ ((X3 ◇ X4) ◇ (((X0 ◇ X0) ◇ X0) ◇ X4))))))) ◇ (X0 ◇ X0)))) = X2 := superpose eq20 eq22 -- superposition 22,20
  have eq168 (X0 X1 X2 X3 X4 : G) : (X2 ◇ X2) = ((X1 ◇ X1) ◇ (X1 ◇ ((X0 ◇ X0) ◇ (((X1 ◇ X1) ◇ X1) ◇ (X2 ◇ (X3 ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ ((X3 ◇ X4) ◇ (((X0 ◇ X0) ◇ X0) ◇ X4)))))))))) := superpose eq20 eq7 -- superposition 7,20
  have eq169 (X0 X2 X3 X4 : G) : (X2 ◇ X2) = (X2 ◇ (X3 ◇ (((X2 ◇ X2) ◇ X2) ◇ (X0 ◇ ((X3 ◇ X4) ◇ (((X0 ◇ X0) ◇ X0) ◇ X4)))))) := superpose eq19 eq168 -- forward demodulation 168,19
  have eq173 (X0 X1 X2 X3 X4 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X3 ◇ ((((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (X0 ◇ ((X3 ◇ X4) ◇ (((X0 ◇ X0) ◇ X0) ◇ X4))))))))) = X2 := superpose eq28 eq162 -- forward demodulation 162,28
  have eq183 (X1 X2 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ (X2 ◇ ((X1 ◇ X1) ◇ (X1 ◇ X1))))) = X2 := superpose eq169 eq173 -- forward demodulation 173,169
  have eq185 (X1 X2 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ X2)) = X2 := superpose eq28 eq183 -- forward demodulation 183,28
  have eq206 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ X0) = (X2 ◇ ((X0 ◇ X3) ◇ (((X1 ◇ X1) ◇ X2) ◇ X3))) := superpose eq22 eq185 -- superposition 185,22
  have eq208 (X0 X1 : G) : (X1 ◇ X1) = ((X1 ◇ X1) ◇ (X0 ◇ X0)) := superpose eq8 eq185 -- superposition 185,8
  have eq210 (X0 X1 X2 : G) : ((X1 ◇ X1) ◇ ((X1 ◇ X1) ◇ ((X2 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) ◇ X0))) = X2 := superpose eq185 eq22 -- superposition 22,185
  have eq228 (X0 X1 X2 : G) : ((X2 ◇ (((X1 ◇ X1) ◇ (X1 ◇ X1)) ◇ X0)) ◇ X0) = X2 := superpose eq185 eq210 -- forward demodulation 210,185
  have eq232 (X0 X1 X2 : G) : ((X2 ◇ ((X1 ◇ X1) ◇ X0)) ◇ X0) = X2 := superpose eq208 eq228 -- forward demodulation 228,208
  have eq289 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ ((X2 ◇ X2) ◇ (X0 ◇ X0))))) = X1 := superpose eq28 eq22 -- superposition 22,28
  have eq332 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ (X1 ◇ (X2 ◇ X2)))) = X1 := superpose eq208 eq289 -- forward demodulation 289,208
  have eq359 (X0 X1 X2 : G) : ((X2 ◇ X2) ◇ ((X0 ◇ X0) ◇ X1)) = X1 := superpose eq28 eq332 -- forward demodulation 332,28
  have eq2211 (X0 : G) : sK0 ≠ (sK1 ◇ ((((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0) ◇ sK2) ◇ (((X0 ◇ X0) ◇ sK1) ◇ sK2))) := superpose eq232 eq15 -- superposition 15,232
  have eq2230 (X0 : G) : sK0 ≠ ((X0 ◇ X0) ◇ ((((X0 ◇ X0) ◇ sK1) ◇ ((X0 ◇ X0) ◇ sK1)) ◇ sK0)) := superpose eq206 eq2211 -- forward demodulation 2211,206
  subsumption eq2230 eq359

theorem Equation42323216_implies_Equation67953691 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation67953691 G := by
  intro x y z
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

theorem Equation71553983_implies_Equation42323216 (G : Type*) [Magma G] [Finite G] (h : Equation71553983 G) : Equation42323216 G := by
  have onto0 (y : G) : Function.Surjective (fun v => ((y ◇ y) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => ((y ◇ y) ◇ ((t ◇ y) ◇ ((x ◇ (t ◇ t)) ◇ (y ◇ t))))) := by
      intro a b hab
      exact (h a y t t).trans
        ((congrArg (fun hole : G => hole) hab).trans (h b y t t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨((t ◇ y) ◇ ((a ◇ (t ◇ t)) ◇ (y ◇ t))), ha⟩
  let finv0 (y t : G) : G := Classical.choose (onto0 y t)
  have h0r (y a : G) : ((y ◇ y) ◇ (finv0 y a)) = a := Classical.choose_spec (onto0 y a)
  have h0l (y a : G) : finv0 y ((y ◇ y) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto0 y) (h0r y ((y ◇ y) ◇ a))
  have onto1 (z y : G) : Function.Surjective (fun v => ((z ◇ y) ◇ v)) := by
    intro t
    have inj : Function.Injective (fun x : G => ((z ◇ y) ◇ ((x ◇ (t ◇ z)) ◇ (y ◇ t)))) := by
      intro a b hab
      exact (h a y z t).trans
        ((congrArg (fun hole : G => ((y ◇ y) ◇ hole)) hab).trans (h b y z t).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨((a ◇ (t ◇ z)) ◇ (y ◇ t)), ha⟩
  let finv1 (z y t : G) : G := Classical.choose (onto1 z y t)
  have h1r (z y a : G) : ((z ◇ y) ◇ (finv1 z y a)) = a := Classical.choose_spec (onto1 z y a)
  have h1l (z y a : G) : finv1 z y ((z ◇ y) ◇ a) = a :=
    Finite.injective_iff_surjective.mpr (onto1 z y) (h1r z y ((z ◇ y) ◇ a))
  have onto2 (y w : G) : Function.Surjective (fun v => (v ◇ (y ◇ w))) := by
    intro t
    have inj : Function.Injective (fun x : G => ((x ◇ (w ◇ t)) ◇ (y ◇ w))) := by
      intro a b hab
      exact (h a y t w).trans
        ((congrArg (fun hole : G => ((y ◇ y) ◇ ((t ◇ y) ◇ hole))) hab).trans (h b y t w).symm)
    obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp inj t
    exact ⟨(a ◇ (w ◇ t)), ha⟩
  let finv2 (y w t : G) : G := Classical.choose (onto2 y w t)
  have h2r (y w a : G) : ((finv2 y w a) ◇ (y ◇ w)) = a := Classical.choose_spec (onto2 y w a)
  have h2l (y w a : G) : finv2 y w (a ◇ (y ◇ w)) = a :=
    Finite.injective_iff_surjective.mpr (onto2 y w) (h2r y w (a ◇ (y ◇ w)))
  by_contra nh
  simp only [not_forall] at nh
  obtain ⟨sK0, sK1, sK2, nh⟩ := nh
  have eq12 (X0 X1 X2 X3 : G) : ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ (X1 ◇ X3)))) = X0 := mod_symm (h ..)
  have eq13 (X0 X1 : G) : ((X0 ◇ X0) ◇ (finv0 X0 X1)) = X1 := mod_symm (h0r ..)
  have eq14 (X0 X1 : G) : (finv0 X0 ((X0 ◇ X0) ◇ X1)) = X1 := mod_symm (h0l ..)
  have eq15 (X0 X1 X2 : G) : ((X0 ◇ X1) ◇ (finv1 X0 X1 X2)) = X2 := mod_symm (h1r ..)
  have eq16 (X0 X1 X2 : G) : (finv1 X0 X1 ((X0 ◇ X1) ◇ X2)) = X2 := mod_symm (h1l ..)
  have eq17 (X0 X1 X2 : G) : ((finv2 X0 X1 X2) ◇ (X0 ◇ X1)) = X2 := mod_symm (h2r ..)
  have eq18 (X0 X1 X2 : G) : (finv2 X0 X1 (X2 ◇ (X0 ◇ X1))) = X2 := mod_symm (h2l ..)
  have eq19 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq24 (X0 X1 X2 : G) : (finv1 (X1 ◇ X1) (finv0 X1 X0) (X0 ◇ X2)) = X2 := superpose eq13 eq16 -- superposition 16,13
  have eq34 (X0 X1 X2 : G) : (finv2 (X1 ◇ X1) (finv0 X1 X0) (X2 ◇ X0)) = X2 := superpose eq13 eq18 -- superposition 18,13
  have eq36 (X0 X1 X2 X3 : G) : (finv2 (finv2 X1 X2 X0) (X1 ◇ X2) (X3 ◇ X0)) = X3 := superpose eq17 eq18 -- superposition 18,17
  have eq57 (X0 X1 X2 X3 : G) : (finv2 X3 X2 X0) = ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ (X0 ◇ (X1 ◇ X3)))) := superpose eq17 eq12 -- superposition 12,17
  have eq63 (X0 X1 X2 X3 : G) : ((X2 ◇ X1) ◇ ((X0 ◇ (X3 ◇ X2)) ◇ (X1 ◇ X3))) = (finv0 X1 X0) := superpose eq12 eq14 -- superposition 14,12
  have eq105 (X0 X1 X2 : G) : (X2 ◇ X2) = (finv2 (X1 ◇ X1) (finv0 X1 (finv0 X2 X0)) X0) := superpose eq13 eq34 -- superposition 34,13
  have eq355 (X0 X1 X2 X3 X4 : G) : (X3 ◇ X4) = (finv2 (finv2 X1 X2 (finv1 X3 X4 X0)) (X1 ◇ X2) X0) := superpose eq15 eq36 -- superposition 36,15
  have eq399 (X0 X1 X2 X3 : G) : (finv0 X2 (finv2 X3 X1 X0)) = ((X1 ◇ X2) ◇ (X0 ◇ (X2 ◇ X3))) := superpose eq17 eq63 -- superposition 63,17
  have eq414 (X0 X1 X2 : G) : ((X1 ◇ (X2 ◇ X0)) ◇ (X0 ◇ X2)) = (finv0 X0 (finv0 X0 X1)) := superpose eq63 eq14 -- superposition 14,63
  have eq416 (X0 X1 X2 X3 : G) : ((X1 ◇ (X3 ◇ X2)) ◇ (X0 ◇ X3)) = (finv1 X2 X0 (finv0 X0 X1)) := superpose eq63 eq16 -- superposition 16,63
  have eq470 (X0 X1 X2 X3 : G) : ((finv2 (X0 ◇ X0) (finv0 X0 (finv0 X1 X2)) X2) ◇ (finv0 X1 X3)) = X3 := superpose eq105 eq13 -- superposition 13,105
  have eq471 (X0 X1 X2 X3 : G) : (finv0 X1 ((finv2 (X0 ◇ X0) (finv0 X0 (finv0 X1 X2)) X2) ◇ X3)) = X3 := superpose eq105 eq14 -- superposition 14,105
  have eq561 (X0 X1 X2 X3 : G) : (finv2 X1 X2 (finv2 X3 X1 X0)) = ((X3 ◇ X3) ◇ ((X2 ◇ X3) ◇ X0)) := superpose eq17 eq57 -- superposition 57,17
  have eq4459 (X0 X1 X2 : G) : (finv0 X2 (finv0 X2 (finv2 X1 X2 X0))) = (X0 ◇ (X2 ◇ X1)) := superpose eq17 eq414 -- superposition 414,17
  have eq4505 (X0 X1 : G) : (X0 ◇ X1) = (finv0 (X1 ◇ X0) (finv0 X0 (finv0 X0 (X1 ◇ X0)))) := superpose eq414 eq14 -- superposition 14,414
  have eq4512 (X0 X1 X2 : G) : (X1 ◇ (X2 ◇ X0)) = (finv2 X0 X2 (finv0 X0 (finv0 X0 X1))) := superpose eq414 eq18 -- superposition 18,414
  have eq5120 (X0 X1 X2 : G) : (((X1 ◇ X1) ◇ X0) ◇ (X2 ◇ X1)) = (finv2 X1 X2 (finv0 X1 X0)) := superpose eq14 eq4512 -- superposition 4512,14
  have eq5122 (X0 X1 X2 X3 : G) : ((finv2 X2 X1 X0) ◇ (X3 ◇ X1)) = (finv2 X1 X3 (X0 ◇ (X1 ◇ X2))) := superpose eq4459 eq4512 -- superposition 4512,4459
  have eq9032 (X0 X1 X2 X3 : G) : (finv0 X1 (finv2 X2 X3 (finv2 X1 X2 X0))) = ((X3 ◇ X1) ◇ X0) := superpose eq17 eq399 -- superposition 399,17
  have eq9382 (X0 X1 X2 : G) : (X1 ◇ X2) = (finv0 (X2 ◇ X0) (finv1 X0 X1 (finv0 X1 (X2 ◇ X0)))) := superpose eq416 eq14 -- superposition 14,416
  have eq9389 (X0 X1 X2 X3 : G) : (X2 ◇ (X3 ◇ X0)) = (finv2 X1 X3 (finv1 X0 X1 (finv0 X1 X2))) := superpose eq416 eq18 -- superposition 18,416
  have eq10486 (X0 X1 X2 X3 X4 : G) : (finv2 X4 X1 X3) = (finv2 X0 X1 (finv2 X2 X0 (X3 ◇ (X2 ◇ X4)))) := superpose eq561 eq57 -- superposition 57,561
  have eq10637 (X0 X1 X2 X3 X4 : G) : (finv2 X4 X1 X3) = (finv2 X0 X1 ((finv2 X4 X2 X3) ◇ (X0 ◇ X2))) := superpose eq5122 eq10486 -- forward demodulation 10486,5122
  have eq10655 (X0 X1 X2 X3 X4 : G) : (finv2 X4 X1 X3) = ((finv2 X2 X0 (finv2 X4 X2 X3)) ◇ (X1 ◇ X0)) := superpose eq5122 eq10637 -- forward demodulation 10637,5122
  have eq11573 (X0 X1 X2 : G) : (X1 ◇ (X2 ◇ X2)) = (finv0 X0 (finv1 (finv0 X2 X0) X1 (finv0 X1 X0))) := superpose eq13 eq9382 -- superposition 9382,13
  have eq12238 (X0 X1 : G) : (finv2 X0 X1 (finv0 X0 (X0 ◇ X1))) = (finv0 X1 (finv0 X1 (X0 ◇ X0))) := superpose eq5120 eq414 -- superposition 414,5120
  have eq13856 (X0 X1 X2 : G) : ((X2 ◇ X1) ◇ (finv0 X1 (X1 ◇ X0))) = (finv0 X1 (finv2 X0 X2 (finv0 X0 (finv0 X0 (X1 ◇ X1))))) := superpose eq12238 eq9032 -- superposition 9032,12238
  have eq13863 (X0 X1 X2 : G) : ((X2 ◇ X1) ◇ (finv0 X1 (X1 ◇ X0))) = (finv0 X1 ((X1 ◇ X1) ◇ (X2 ◇ X0))) := superpose eq4512 eq13856 -- forward demodulation 13856,4512
  have eq13865 (X0 X1 X2 : G) : (X2 ◇ X0) = ((X2 ◇ X1) ◇ (finv0 X1 (X1 ◇ X0))) := superpose eq14 eq13863 -- forward demodulation 13863,14
  have eq14038 (X0 X1 X2 : G) : (finv0 X2 (X2 ◇ X1)) = (finv1 X0 X2 (X0 ◇ X1)) := superpose eq13865 eq16 -- superposition 16,13865
  have eq14358 (X0 X1 X2 X3 : G) : (finv1 X0 X1 (X0 ◇ X2)) = (finv1 X3 X1 (X3 ◇ X2)) := superpose eq14038 eq14038 -- superposition 14038,14038
  have eq14785 (X0 X1 X2 : G) : (finv1 X0 (finv0 X1 (X1 ◇ X1)) (X0 ◇ X2)) = X2 := superpose eq14358 eq24 -- superposition 24,14358
  have eq15042 (X0 X1 X2 X3 X4 : G) : (finv2 (finv2 X3 X4 X0) (X3 ◇ X4) (X1 ◇ X0)) = (X1 ◇ (finv0 X2 (X2 ◇ X2))) := superpose eq14785 eq355 -- superposition 355,14785
  have eq15070 (X1 X2 : G) : (X1 ◇ (finv0 X2 (X2 ◇ X2))) = X1 := superpose eq36 eq15042 -- forward demodulation 15042,36
  have eq15315 (X0 X1 X2 : G) : (X1 ◇ (finv0 X2 (X2 ◇ X2))) = ((X1 ◇ X0) ◇ (finv0 X0 X0)) := superpose eq15070 eq13865 -- superposition 13865,15070
  have eq15317 (X0 X1 X2 : G) : (finv1 X0 X1 X0) = (finv0 X1 (X1 ◇ (finv0 X2 (X2 ◇ X2)))) := superpose eq15070 eq14038 -- superposition 14038,15070
  have eq15319 (X0 X1 X2 X3 : G) : (finv1 X0 X1 X0) = (finv1 X3 X1 (X3 ◇ (finv0 X2 (X2 ◇ X2)))) := superpose eq15070 eq14358 -- superposition 14358,15070
  have eq15341 (X0 X1 X3 : G) : (finv1 X0 X1 X0) = (finv1 X3 X1 X3) := superpose eq15070 eq15319 -- forward demodulation 15319,15070
  have eq15343 (X0 X1 : G) : (finv0 X1 X1) = (finv1 X0 X1 X0) := superpose eq15070 eq15317 -- forward demodulation 15317,15070
  have eq15345 (X0 X1 : G) : ((X1 ◇ X0) ◇ (finv0 X0 X0)) = X1 := superpose eq15070 eq15315 -- forward demodulation 15315,15070
  have eq15546 (X0 : G) : (finv0 (finv0 X0 X0) (finv0 X0 X0)) = X0 := superpose eq15343 eq24 -- superposition 24,15343
  have eq15574 (X0 X1 : G) : (X0 ◇ (X0 ◇ X0)) = (finv0 X1 (finv0 X0 X0)) := superpose eq15343 eq11573 -- superposition 11573,15343
  have eq15591 (X0 : G) : (X0 ◇ (X0 ◇ X0)) = X0 := superpose eq15574 eq15546 -- forward demodulation 15546,15574
  have eq15826 (X0 X1 X2 : G) : (finv0 (X0 ◇ X0) (finv2 X1 X0 X2)) = (X0 ◇ (X2 ◇ ((X0 ◇ X0) ◇ X1))) := superpose eq15591 eq399 -- superposition 399,15591
  have eq15845 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = ((X1 ◇ X0) ◇ (finv0 X0 X0)) := superpose eq15591 eq13865 -- superposition 13865,15591
  have eq15859 (X0 X1 : G) : (X1 ◇ (X0 ◇ X0)) = X1 := superpose eq15345 eq15845 -- forward demodulation 15845,15345
  have eq16149 (X0 X1 X2 : G) : (finv2 X1 X2 X0) = ((X1 ◇ X1) ◇ ((X2 ◇ X1) ◇ X0)) := superpose eq15859 eq57 -- superposition 57,15859
  have eq16311 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ X2)) = (finv1 X2 X1 (finv0 X1 X0)) := superpose eq15859 eq416 -- superposition 416,15859
  have eq16312 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = (finv0 X1 (finv0 X1 X0)) := superpose eq15859 eq414 -- superposition 414,15859
  have eq16314 (X0 X1 : G) : (finv2 X0 X0 X1) = X1 := superpose eq15859 eq17 -- superposition 17,15859
  have eq16329 (X0 X1 X2 X3 : G) : (finv2 X0 X1 (finv2 X2 X0 X3)) = (finv2 X2 X1 X3) := superpose eq15859 eq10655 -- superposition 10655,15859
  have eq16344 (X0 X1 : G) : (finv0 X1 (finv0 X1 X0)) = X0 := superpose eq15859 eq16312 -- forward demodulation 16312,15859
  have eq16861 (X0 X1 X2 : G) : (finv1 (finv0 X1 X2) X0 (finv0 X0 X2)) = (finv0 X2 (X0 ◇ (X1 ◇ X1))) := superpose eq11573 eq16344 -- superposition 16344,11573
  have eq16874 (X0 X1 X2 : G) : (X0 ◇ (X1 ◇ X2)) = (finv2 X2 X1 X0) := superpose eq16344 eq4512 -- superposition 4512,16344
  have eq16901 (X0 X1 X2 X3 : G) : (finv0 X2 X0) = ((finv2 (X1 ◇ X1) (finv0 X1 (finv0 X2 X3)) X3) ◇ X0) := superpose eq16344 eq470 -- superposition 470,16344
  have eq16926 (X0 X1 X2 : G) : (finv0 X2 X0) = (finv1 (finv0 X1 X2) X0 (finv0 X0 X2)) := superpose eq15859 eq16861 -- forward demodulation 16861,15859
  have eq16933 (X0 X1 X2 : G) : (finv0 X2 X0) = (X2 ◇ (X0 ◇ (finv0 X1 X2))) := superpose eq16311 eq16926 -- forward demodulation 16926,16311
  have eq16936 (X0 X1 X2 : G) : (finv0 X2 X0) = (finv2 (finv0 X1 X2) X0 X2) := superpose eq16874 eq16933 -- forward demodulation 16933,16874
  have eq17568 (X0 X1 : G) : (finv1 X0 (finv0 X1 X1) X0) = X1 := superpose eq15341 eq24 -- superposition 24,15341
  have eq17969 (X0 X1 X2 : G) : (X1 ◇ (X2 ◇ (finv0 (finv0 X0 X0) X1))) = (finv2 (finv0 X0 X0) X2 X0) := superpose eq17568 eq9389 -- superposition 9389,17568
  have eq17994 (X0 X1 : G) : (finv0 X1 X0) = ((finv0 X0 X0) ◇ ((finv0 X0 X0) ◇ (finv0 X0 X0))) := superpose eq17568 eq11573 -- superposition 11573,17568
  have eq17998 (X0 X1 : G) : (finv0 X1 X0) = (finv0 X0 X0) := superpose eq15859 eq17994 -- forward demodulation 17994,15859
  have eq18000 (X0 X1 X2 : G) : (finv0 X0 X2) = (X1 ◇ (X2 ◇ (finv0 (finv0 X0 X0) X1))) := superpose eq16936 eq17969 -- forward demodulation 17969,16936
  have eq18007 (X0 X1 X2 : G) : (finv0 X0 X2) = (finv2 (finv0 (finv0 X0 X0) X1) X2 X1) := superpose eq16874 eq18000 -- forward demodulation 18000,16874
  have eq18008 (X0 X1 X2 : G) : (finv0 X1 X2) = (finv0 X0 X2) := superpose eq16936 eq18007 -- forward demodulation 18007,16936
  have eq18326 (X0 X1 X2 X3 : G) : (finv0 X1 ((finv2 (X2 ◇ X2) (finv0 X2 (finv0 X0 X1)) X1) ◇ X3)) = X3 := superpose eq17998 eq471 -- superposition 471,17998
  have eq18349 (X0 X1 X3 : G) : (finv0 X1 (finv0 X0 X3)) = X3 := superpose eq16901 eq18326 -- forward demodulation 18326,16901
  have eq18791 (X0 X1 X2 : G) : (X2 ◇ X1) = (finv0 (X1 ◇ X2) (finv0 X2 (finv0 X0 (X1 ◇ X2)))) := superpose eq18008 eq4505 -- superposition 4505,18008
  have eq18809 (X0 X1 X2 X3 X4 : G) : ((X2 ◇ X3) ◇ X4) = (finv0 X0 (finv2 X1 X2 (finv2 X3 X1 X4))) := superpose eq18008 eq9032 -- superposition 9032,18008
  have eq18824 (X0 X2 X3 X4 : G) : ((X2 ◇ X3) ◇ X4) = (finv0 X0 (finv2 X3 X2 X4)) := superpose eq16329 eq18809 -- forward demodulation 18809,16329
  have eq18837 (X0 X1 X2 : G) : (X2 ◇ X1) = (finv0 X0 (X1 ◇ X2)) := superpose eq18349 eq18791 -- forward demodulation 18791,18349
  have eq25585 (X0 X1 X2 X3 : G) : (finv0 X3 (X0 ◇ X1)) = ((finv0 X2 (X2 ◇ X1)) ◇ (X0 ◇ X2)) := superpose eq13865 eq18837 -- superposition 18837,13865
  have eq25663 (X0 X1 X2 X3 : G) : (finv0 X3 (X0 ◇ X1)) = (finv2 X2 X0 (finv0 X2 (X2 ◇ X1))) := superpose eq16874 eq25585 -- forward demodulation 25585,16874
  have eq25671 (X0 X1 X2 X3 : G) : (finv0 X3 (X0 ◇ X1)) = (finv2 X2 X0 (X1 ◇ X2)) := superpose eq18837 eq25663 -- forward demodulation 25663,18837
  have eq25673 (X0 X1 X2 : G) : (X1 ◇ X0) = (finv2 X2 X0 (X1 ◇ X2)) := superpose eq18837 eq25671 -- forward demodulation 25671,18837
  have eq36382 : sK0 ≠ (sK1 ◇ (finv2 sK2 ((sK1 ◇ sK1) ◇ sK1) (((sK1 ◇ sK1) ◇ sK0) ◇ sK2))) := superpose eq16874 eq19 -- superposition 19,16874
  have eq36389 : sK0 ≠ (sK1 ◇ (((sK1 ◇ sK1) ◇ sK0) ◇ ((sK1 ◇ sK1) ◇ sK1))) := superpose eq25673 eq36382 -- forward demodulation 36382,25673
  have eq36432 : sK0 ≠ (finv0 (sK1 ◇ sK1) (finv2 sK1 sK1 ((sK1 ◇ sK1) ◇ sK0))) := superpose eq15826 eq36389 -- forward demodulation 36389,15826
  have eq36439 : sK0 ≠ ((sK1 ◇ sK1) ◇ ((sK1 ◇ sK1) ◇ sK0)) := superpose eq18824 eq36432 -- forward demodulation 36432,18824
  have eq36442 : sK0 ≠ (finv2 sK1 sK1 sK0) := superpose eq16149 eq36439 -- forward demodulation 36439,16149
  subsumption eq36442 eq16314

theorem Equation42323216_implies_Equation71553983 (G : Type*) [Magma G]
    (h : Equation42323216 G) : Equation71553983 G := by
  intro x y z w
  obtain ⟨W⟩ := Ward.ofHN h x
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation157258961_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation157258961
#print axioms HNAllLaws.Equation42323216_implies_Equation163863870
#print axioms HNAllLaws.Equation163867138_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation163867138
#print axioms HNAllLaws.Equation42323216_implies_Equation163869006
#print axioms HNAllLaws.Equation163870947_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation163870947
#print axioms HNAllLaws.Equation42323216_implies_Equation163875310
#print axioms HNAllLaws.Equation163876945_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation163876945
#print axioms HNAllLaws.Equation42323216_implies_Equation48273390
#print axioms HNAllLaws.Equation67953691_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation67953691
#print axioms HNAllLaws.Equation71553983_implies_Equation42323216
#print axioms HNAllLaws.Equation42323216_implies_Equation71553983
