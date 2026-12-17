import equational_theories.HNAllLaws.Laws
import equational_theories.HNAllLaws.Ward
import equational_theories.Superposition

namespace HNAllLaws

/-- José Brox's published Prover9 square certificate, replayed with ETP superposition. -/
private theorem squares71557731 {G : Type*} [Magma G]
    (h : Equation71557731 G) : Equation40 G := by
  have p2 : ∀ (x y z u : G), x = ((y ◇ y) ◇ ((z ◇ u) ◇ ((x ◇ (y ◇ z)) ◇ (u ◇ y)))) := h
  have p3 : ∀ (x y z u : G), ((x ◇ x) ◇ ((y ◇ z) ◇ ((u ◇ (x ◇ y)) ◇ (z ◇ x)))) = u := by intro x y z u; symm; apply p2
  have p5 : ∀ (x y z u w v5 : G), ((x ◇ x) ◇ (y ◇ ((z ◇ (x ◇ (u ◇ u))) ◇ (((w ◇ v5) ◇ ((y ◇ (u ◇ w)) ◇ (v5 ◇ u))) ◇ x)))) = z := by intro x y z u w v5; exact superpose p3 p3
  have p6 : ∀ (x y z u w v5 : G), (((x ◇ x) ◇ (x ◇ x)) ◇ ((((y ◇ z) ◇ ((u ◇ (x ◇ y)) ◇ (z ◇ x))) ◇ w) ◇ ((v5 ◇ u) ◇ (w ◇ (x ◇ x))))) = v5 := by intro x y z u w v5; exact superpose p3 p3
  have p7 : ∀ (x y z u w : G), (((x ◇ y) ◇ (x ◇ y)) ◇ ((((z ◇ (u ◇ x)) ◇ (y ◇ u)) ◇ w) ◇ (z ◇ (w ◇ (x ◇ y))))) = (u ◇ u) := by intro x y z u w; exact superpose p3 p3
  have p8 : ∀ (x y z u w v5 v6 : G), ((x ◇ x) ◇ ((((y ◇ (z ◇ (u ◇ u))) ◇ (((w ◇ v5) ◇ ((x ◇ (u ◇ w)) ◇ (v5 ◇ u))) ◇ z)) ◇ v6) ◇ (y ◇ (v6 ◇ x)))) = (z ◇ z) := by intro x y z u w v5 v6; exact superpose p5 p3
  have p9 : ∀ (x y z u w v5 v6 : G), ((((x ◇ y) ◇ (x ◇ y)) ◇ ((x ◇ y) ◇ (x ◇ y))) ◇ ((((((z ◇ (u ◇ x)) ◇ (y ◇ u)) ◇ w) ◇ (z ◇ (w ◇ (x ◇ y)))) ◇ v5) ◇ ((v6 ◇ (u ◇ u)) ◇ (v5 ◇ ((x ◇ y) ◇ (x ◇ y)))))) = v6 := by intro x y z u w v5 v6; exact superpose p7 p3
  have p10 : ∀ (x y z u w v5 : G), ((((x ◇ y) ◇ ((z ◇ (u ◇ x)) ◇ (y ◇ u))) ◇ ((x ◇ y) ◇ ((z ◇ (u ◇ x)) ◇ (y ◇ u)))) ◇ ((((w ◇ (v5 ◇ (x ◇ y))) ◇ (((z ◇ (u ◇ x)) ◇ (y ◇ u)) ◇ v5)) ◇ (u ◇ u)) ◇ (w ◇ z))) = (v5 ◇ v5) := by intro x y z u w v5; exact superpose p3 p7
  have p11 : ∀ (x y z u w v5 v6 v7 v8 : G), ((((x ◇ y) ◇ ((z ◇ (u ◇ x)) ◇ (y ◇ u))) ◇ ((x ◇ y) ◇ ((z ◇ (u ◇ x)) ◇ (y ◇ u)))) ◇ ((((w ◇ (v5 ◇ (v6 ◇ v6))) ◇ (((v7 ◇ v8) ◇ ((((x ◇ y) ◇ ((z ◇ (u ◇ x)) ◇ (y ◇ u))) ◇ (v6 ◇ v7)) ◇ (v8 ◇ v6))) ◇ v5)) ◇ (u ◇ u)) ◇ (w ◇ z))) = (v5 ◇ v5) := by intro x y z u w v5 v6 v7 v8; exact superpose p3 p8
  have p12 : ∀ (x y z u : G), (((x ◇ x) ◇ (x ◇ x)) ◇ (y ◇ y)) = ((((z ◇ u) ◇ (((x ◇ x) ◇ (x ◇ z)) ◇ (u ◇ x))) ◇ (y ◇ (z ◇ u))) ◇ ((((x ◇ x) ◇ (x ◇ z)) ◇ (u ◇ x)) ◇ y)) := by intro x y z u; exact superpose p10 p6
  have p13 : ∀ (x y z u : G), ((((x ◇ y) ◇ (((z ◇ z) ◇ (z ◇ x)) ◇ (y ◇ z))) ◇ (u ◇ (x ◇ y))) ◇ ((((z ◇ z) ◇ (z ◇ x)) ◇ (y ◇ z)) ◇ u)) = (((z ◇ z) ◇ (z ◇ z)) ◇ (u ◇ u)) := by intro x y z u; symm; apply p12
  have p14 : ∀ (x y z u w v5 v6 v7 : G), ((((x ◇ y) ◇ (x ◇ y)) ◇ ((x ◇ y) ◇ (x ◇ y))) ◇ ((((((z ◇ ((((u ◇ u) ◇ (u ◇ w)) ◇ (v5 ◇ u)) ◇ x)) ◇ (y ◇ (((u ◇ u) ◇ (u ◇ w)) ◇ (v5 ◇ u)))) ◇ v6) ◇ (z ◇ (v6 ◇ (x ◇ y)))) ◇ v7) ◇ ((((u ◇ u) ◇ (u ◇ u)) ◇ ((((u ◇ u) ◇ (u ◇ w)) ◇ (v5 ◇ u)) ◇ (((u ◇ u) ◇ (u ◇ w)) ◇ (v5 ◇ u)))) ◇ (v7 ◇ ((x ◇ y) ◇ (x ◇ y)))))) = (((w ◇ v5) ◇ (((u ◇ u) ◇ (u ◇ w)) ◇ (v5 ◇ u))) ◇ ((((u ◇ u) ◇ (u ◇ w)) ◇ (v5 ◇ u)) ◇ (w ◇ v5))) := by intro x y z u w v5 v6 v7; exact superpose p13 p9
  have p15 : ∀ (u w v5 : G), ((u ◇ u) ◇ (u ◇ u)) = (((w ◇ v5) ◇ (((u ◇ u) ◇ (u ◇ w)) ◇ (v5 ◇ u))) ◇ ((((u ◇ u) ◇ (u ◇ w)) ◇ (v5 ◇ u)) ◇ (w ◇ v5))) := by intro u w v5; exact superpose p9 p14
  have p16 : ∀ (x y z : G), (((x ◇ y) ◇ (((z ◇ z) ◇ (z ◇ x)) ◇ (y ◇ z))) ◇ ((((z ◇ z) ◇ (z ◇ x)) ◇ (y ◇ z)) ◇ (x ◇ y))) = ((z ◇ z) ◇ (z ◇ z)) := by intro x y z; symm; apply p15
  have p17 : ∀ (x y z u w : G), ((x ◇ x) ◇ (((y ◇ y) ◇ (y ◇ y)) ◇ ((z ◇ (x ◇ ((u ◇ w) ◇ (((y ◇ y) ◇ (y ◇ u)) ◇ (w ◇ y))))) ◇ (((((y ◇ y) ◇ (y ◇ u)) ◇ (w ◇ y)) ◇ (u ◇ w)) ◇ x)))) = z := by intro x y z u w; exact superpose p16 p3
  have p18 : ∀ (x y z u w : G), ((x ◇ (((y ◇ y) ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((x ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y))) ◇ ((((y ◇ y) ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((x ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((x ◇ (z ◇ u)) ◇ (w ◇ z)))))) = ((y ◇ y) ◇ (y ◇ y)) := by intro x y z u w; exact superpose p3 p16
  have p19 : ∀ (x y z u w : G), ((x ◇ (((y ◇ y) ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((x ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y))) ◇ ((((y ◇ y) ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((x ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ x)) = ((y ◇ y) ◇ (y ◇ y)) := by intro x y z u w; exact superpose p3 p18
  have p20 : ∀ (x y z u : G), (((x ◇ x) ◇ (x ◇ x)) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ ((y ◇ (x ◇ x)) ◇ (((((x ◇ x) ◇ (x ◇ z)) ◇ (u ◇ x)) ◇ (z ◇ u)) ◇ (x ◇ x))))) = y := by intro x y z u; exact superpose p16 p6
  have p21 : ∀ (x y z u w v5 v6 : G), (((x ◇ x) ◇ (x ◇ x)) ◇ (y ◇ y)) = ((((z ◇ u) ◇ (((x ◇ x) ◇ (x ◇ z)) ◇ (u ◇ x))) ◇ (y ◇ (w ◇ w))) ◇ (((v5 ◇ v6) ◇ ((((z ◇ u) ◇ (((x ◇ x) ◇ (x ◇ z)) ◇ (u ◇ x))) ◇ (w ◇ v5)) ◇ (v6 ◇ w))) ◇ y)) := by intro x y z u w v5 v6; exact superpose p11 p6
  have p22 : ∀ (x y z u w v5 v6 : G), ((((x ◇ y) ◇ (((z ◇ z) ◇ (z ◇ x)) ◇ (y ◇ z))) ◇ (u ◇ (w ◇ w))) ◇ (((v5 ◇ v6) ◇ ((((x ◇ y) ◇ (((z ◇ z) ◇ (z ◇ x)) ◇ (y ◇ z))) ◇ (w ◇ v5)) ◇ (v6 ◇ w))) ◇ u)) = (((z ◇ z) ◇ (z ◇ z)) ◇ (u ◇ u)) := by intro x y z u w v5 v6; symm; apply p21
  have p23 : ∀ (x y z u w v5 v6 v7 v8 v9 v10 : G), ((((x ◇ y) ◇ (x ◇ y)) ◇ ((x ◇ y) ◇ (x ◇ y))) ◇ ((((((z ◇ (((u ◇ w) ◇ ((((v5 ◇ v6) ◇ (((v7 ◇ v7) ◇ (v7 ◇ v5)) ◇ (v6 ◇ v7))) ◇ (v8 ◇ u)) ◇ (w ◇ v8))) ◇ x)) ◇ (y ◇ ((u ◇ w) ◇ ((((v5 ◇ v6) ◇ (((v7 ◇ v7) ◇ (v7 ◇ v5)) ◇ (v6 ◇ v7))) ◇ (v8 ◇ u)) ◇ (w ◇ v8))))) ◇ v9) ◇ (z ◇ (v9 ◇ (x ◇ y)))) ◇ v10) ◇ ((((v7 ◇ v7) ◇ (v7 ◇ v7)) ◇ (((u ◇ w) ◇ ((((v5 ◇ v6) ◇ (((v7 ◇ v7) ◇ (v7 ◇ v5)) ◇ (v6 ◇ v7))) ◇ (v8 ◇ u)) ◇ (w ◇ v8))) ◇ ((u ◇ w) ◇ ((((v5 ◇ v6) ◇ (((v7 ◇ v7) ◇ (v7 ◇ v5)) ◇ (v6 ◇ v7))) ◇ (v8 ◇ u)) ◇ (w ◇ v8))))) ◇ (v10 ◇ ((x ◇ y) ◇ (x ◇ y)))))) = (((v5 ◇ v6) ◇ (((v7 ◇ v7) ◇ (v7 ◇ v5)) ◇ (v6 ◇ v7))) ◇ (((u ◇ w) ◇ ((((v5 ◇ v6) ◇ (((v7 ◇ v7) ◇ (v7 ◇ v5)) ◇ (v6 ◇ v7))) ◇ (v8 ◇ u)) ◇ (w ◇ v8))) ◇ (v8 ◇ v8))) := by intro x y z u w v5 v6 v7 v8 v9 v10; exact superpose p22 p9
  have p24 : ∀ (v7 v5 v6 u w v8 : G), ((v7 ◇ v7) ◇ (v7 ◇ v7)) = (((v5 ◇ v6) ◇ (((v7 ◇ v7) ◇ (v7 ◇ v5)) ◇ (v6 ◇ v7))) ◇ (((u ◇ w) ◇ ((((v5 ◇ v6) ◇ (((v7 ◇ v7) ◇ (v7 ◇ v5)) ◇ (v6 ◇ v7))) ◇ (v8 ◇ u)) ◇ (w ◇ v8))) ◇ (v8 ◇ v8))) := by intro v7 v5 v6 u w v8; exact superpose p9 p23
  have p25 : ∀ (x y z u w v5 : G), (((x ◇ y) ◇ (((z ◇ z) ◇ (z ◇ x)) ◇ (y ◇ z))) ◇ (((u ◇ w) ◇ ((((x ◇ y) ◇ (((z ◇ z) ◇ (z ◇ x)) ◇ (y ◇ z))) ◇ (v5 ◇ u)) ◇ (w ◇ v5))) ◇ (v5 ◇ v5))) = ((z ◇ z) ◇ (z ◇ z)) := by intro x y z u w v5; symm; apply p24
  have p26 : ∀ (x y z u w v5 v6 : G), (((((x ◇ ((y ◇ z) ◇ y)) ◇ (z ◇ (y ◇ z))) ◇ u) ◇ (x ◇ (u ◇ (y ◇ z)))) ◇ (((w ◇ v5) ◇ ((((((x ◇ ((y ◇ z) ◇ y)) ◇ (z ◇ (y ◇ z))) ◇ u) ◇ ((((y ◇ z) ◇ (y ◇ z)) ◇ ((y ◇ z) ◇ ((x ◇ ((y ◇ z) ◇ y)) ◇ (z ◇ (y ◇ z))))) ◇ (u ◇ (y ◇ z)))) ◇ (v6 ◇ w)) ◇ (v5 ◇ v6))) ◇ (v6 ◇ v6))) = (((y ◇ z) ◇ (y ◇ z)) ◇ ((y ◇ z) ◇ (y ◇ z))) := by intro x y z u w v5 v6; exact superpose p3 p25
  have p27 : ∀ (x y z u w v5 v6 : G), (((((x ◇ ((y ◇ z) ◇ y)) ◇ (z ◇ (y ◇ z))) ◇ u) ◇ (x ◇ (u ◇ (y ◇ z)))) ◇ (((w ◇ v5) ◇ ((((((x ◇ ((y ◇ z) ◇ y)) ◇ (z ◇ (y ◇ z))) ◇ u) ◇ (x ◇ (u ◇ (y ◇ z)))) ◇ (v6 ◇ w)) ◇ (v5 ◇ v6))) ◇ (v6 ◇ v6))) = (((y ◇ z) ◇ (y ◇ z)) ◇ ((y ◇ z) ◇ (y ◇ z))) := by intro x y z u w v5 v6; exact superpose p3 p26
  have p28 : ∀ (x y z u w v5 v6 v7 v8 : G), (((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) ◇ v5) ◇ (x ◇ (v5 ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))))) ◇ (((v6 ◇ v7) ◇ ((((((x ◇ (((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) ◇ v5) ◇ (x ◇ (v5 ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))))) ◇ (v8 ◇ v6)) ◇ (v7 ◇ v8))) ◇ (v8 ◇ v8))) = ((((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))) ◇ (((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) := by intro x y z u w v5 v6 v7 v8; exact superpose p3 p27
  have p29 : ∀ (x y z u w v5 v6 v7 v8 : G), (((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))))) ◇ (((v6 ◇ v7) ◇ ((((((x ◇ (((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) ◇ v5) ◇ (x ◇ (v5 ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))))) ◇ (v8 ◇ v6)) ◇ (v7 ◇ v8))) ◇ (v8 ◇ v8))) = ((((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))) ◇ (((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) := by intro x y z u w v5 v6 v7 v8; exact superpose p3 p28
  have p30 : ∀ (x y z u w v5 v6 v7 v8 : G), (((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (((v6 ◇ v7) ◇ ((((((x ◇ (((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) ◇ v5) ◇ (x ◇ (v5 ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))))) ◇ (v8 ◇ v6)) ◇ (v7 ◇ v8))) ◇ (v8 ◇ v8))) = ((((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))) ◇ (((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) := by intro x y z u w v5 v6 v7 v8; exact superpose p3 p29
  have p31 : ∀ (x y z u w v5 v6 v7 v8 : G), (((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (((v6 ◇ v7) ◇ ((((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) ◇ v5) ◇ (x ◇ (v5 ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))))) ◇ (v8 ◇ v6)) ◇ (v7 ◇ v8))) ◇ (v8 ◇ v8))) = ((((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))) ◇ (((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) := by intro x y z u w v5 v6 v7 v8; exact superpose p3 p30
  have p32 : ∀ (x y z u w v5 v6 v7 v8 : G), (((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (((v6 ◇ v7) ◇ ((((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))))) ◇ (v8 ◇ v6)) ◇ (v7 ◇ v8))) ◇ (v8 ◇ v8))) = ((((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))) ◇ (((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) := by intro x y z u w v5 v6 v7 v8; exact superpose p3 p31
  have p33 : ∀ (x y z u w v5 v6 v7 v8 : G), (((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (((v6 ◇ v7) ◇ ((((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (v8 ◇ v6)) ◇ (v7 ◇ v8))) ◇ (v8 ◇ v8))) = ((((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))) ◇ (((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) := by intro x y z u w v5 v6 v7 v8; exact superpose p3 p32
  have p34 : ∀ (x y z u w v5 v6 v7 v8 : G), (((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (((v6 ◇ v7) ◇ ((((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (v8 ◇ v6)) ◇ (v7 ◇ v8))) ◇ (v8 ◇ v8))) = ((y ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))))) ◇ (((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) := by intro x y z u w v5 v6 v7 v8; exact superpose p3 p33
  have p35 : ∀ (x y z u w v5 v6 v7 v8 : G), (((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (((v6 ◇ v7) ◇ ((((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (v8 ◇ v6)) ◇ (v7 ◇ v8))) ◇ (v8 ◇ v8))) = ((y ◇ y) ◇ (((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))) ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) := by intro x y z u w v5 v6 v7 v8; exact superpose p3 p34
  have p36 : ∀ (x y z u w v5 v6 v7 v8 : G), (((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (((v6 ◇ v7) ◇ ((((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (v8 ◇ v6)) ◇ (v7 ◇ v8))) ◇ (v8 ◇ v8))) = ((y ◇ y) ◇ (y ◇ ((z ◇ z) ◇ ((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z)))))) := by intro x y z u w v5 v6 v7 v8; exact superpose p3 p35
  have p37 : ∀ (x y z u w v5 v6 v7 v8 : G), (((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (((v6 ◇ v7) ◇ ((((((x ◇ (y ◇ (z ◇ z))) ◇ (((u ◇ w) ◇ ((y ◇ (z ◇ u)) ◇ (w ◇ z))) ◇ y)) ◇ v5) ◇ (x ◇ (v5 ◇ y))) ◇ (v8 ◇ v6)) ◇ (v7 ◇ v8))) ◇ (v8 ◇ v8))) = ((y ◇ y) ◇ (y ◇ y)) := by intro x y z u w v5 v6 v7 v8; exact superpose p3 p36
  have p38 : ∀ (x y z u : G), (((x ◇ x) ◇ (x ◇ x)) ◇ ((((((x ◇ x) ◇ (x ◇ (y ◇ y))) ◇ (((z ◇ u) ◇ ((x ◇ (y ◇ z)) ◇ (u ◇ y))) ◇ x)) ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ ((x ◇ x) ◇ (x ◇ x)))) = ((((x ◇ x) ◇ (x ◇ (y ◇ y))) ◇ (((z ◇ u) ◇ ((x ◇ (y ◇ z)) ◇ (u ◇ y))) ◇ x)) ◇ x) := by intro x y z u; exact superpose p37 p5
  have p39 : ∀ (x y z u : G), (((x ◇ x) ◇ (x ◇ x)) ◇ ((((x ◇ x) ◇ (x ◇ (y ◇ y))) ◇ (((z ◇ u) ◇ ((x ◇ (y ◇ z)) ◇ (u ◇ y))) ◇ x)) ◇ x)) = ((((x ◇ x) ◇ (x ◇ (y ◇ y))) ◇ (((z ◇ u) ◇ ((x ◇ (y ◇ z)) ◇ (u ◇ y))) ◇ x)) ◇ x) := by intro x y z u; exact superpose p38 p3
  have p40 : ∀ (x y z u : G), ((x ◇ x) ◇ ((x ◇ (((x ◇ x) ◇ (x ◇ (y ◇ y))) ◇ (((z ◇ u) ◇ ((x ◇ (y ◇ z)) ◇ (u ◇ y))) ◇ x))) ◇ ((((x ◇ x) ◇ (x ◇ (y ◇ y))) ◇ (((z ◇ u) ◇ ((x ◇ (y ◇ z)) ◇ (u ◇ y))) ◇ x)) ◇ x))) = (x ◇ x) := by intro x y z u; exact superpose p39 p3
  have p41 : ∀ (x : G), ((x ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x))) = (x ◇ x) := by intro x; exact superpose p19 p40
  have p42 : ∀ (x y z u w v5 : G), ((x ◇ x) ◇ ((y ◇ y) ◇ ((z ◇ (x ◇ (y ◇ y))) ◇ (((y ◇ (((y ◇ y) ◇ (y ◇ (u ◇ u))) ◇ (((w ◇ v5) ◇ ((y ◇ (u ◇ w)) ◇ (v5 ◇ u))) ◇ y))) ◇ ((((y ◇ y) ◇ (y ◇ (u ◇ u))) ◇ (((w ◇ v5) ◇ ((y ◇ (u ◇ w)) ◇ (v5 ◇ u))) ◇ y)) ◇ y)) ◇ x)))) = z := by intro x y z u w v5; exact superpose p39 p5
  have p43 : ∀ (x y z : G), ((x ◇ x) ◇ ((y ◇ y) ◇ ((z ◇ (x ◇ (y ◇ y))) ◇ (((y ◇ y) ◇ (y ◇ y)) ◇ x)))) = z := by intro x y z; exact superpose p19 p42
  have p44 : ∀ (x y : G), (((x ◇ x) ◇ (x ◇ x)) ◇ (((((x ◇ x) ◇ (y ◇ x)) ◇ (x ◇ y)) ◇ (x ◇ x)) ◇ (x ◇ x))) = (y ◇ y) := by intro x y; exact superpose p41 p7
  have p45 : ∀ (x y z : G), (((x ◇ x) ◇ (x ◇ x)) ◇ ((((y ◇ z) ◇ ((x ◇ (x ◇ y)) ◇ (z ◇ x))) ◇ (x ◇ x)) ◇ (x ◇ x))) = x := by intro x y z; exact superpose p41 p6
  have p46 : ∀ (x : G), (((x ◇ x) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ ((x ◇ x) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ (x ◇ x))))) = (x ◇ x) := by intro x; exact superpose p41 p43
  have p47 : ∀ (x : G), (((x ◇ x) ◇ (x ◇ x)) ◇ (x ◇ x)) = (x ◇ x) := by intro x; exact superpose p3 p46
  have p48 : ∀ (x y z : G), ((x ◇ x) ◇ ((y ◇ y) ◇ ((z ◇ (x ◇ ((y ◇ y) ◇ (y ◇ y)))) ◇ ((y ◇ y) ◇ x)))) = z := by intro x y z; exact superpose p47 p3
  have p49 : ∀ (x y : G), ((x ◇ x) ◇ ((x ◇ y) ◇ ((x ◇ x) ◇ (y ◇ x)))) = ((x ◇ x) ◇ (x ◇ x)) := by intro x y; exact superpose p47 p3
  have p50 : ∀ (x : G), (((x ◇ x) ◇ (x ◇ x)) ◇ ((((x ◇ x) ◇ (x ◇ x)) ◇ (x ◇ x)) ◇ (x ◇ x))) = ((x ◇ x) ◇ (x ◇ x)) := by intro x; exact superpose p47 p16
  have p51 : ∀ (x : G), (((x ◇ x) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x))) = ((x ◇ x) ◇ (x ◇ x)) := by intro x; exact superpose p47 p50
  have p52 : ∀ (x y : G), (((x ◇ x) ◇ (x ◇ x)) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ ((y ◇ (x ◇ x)) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ (x ◇ x))))) = y := by intro x y; exact superpose p47 p20
  have p53 : ∀ (x y : G), (((x ◇ x) ◇ (x ◇ x)) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ ((y ◇ (x ◇ x)) ◇ (x ◇ x)))) = y := by intro x y; exact superpose p47 p52
  have p54 : ∀ (x y z : G), ((x ◇ x) ◇ (((y ◇ y) ◇ (y ◇ y)) ◇ ((z ◇ (x ◇ ((y ◇ y) ◇ (y ◇ y)))) ◇ (((((y ◇ y) ◇ (y ◇ y)) ◇ (y ◇ y)) ◇ (y ◇ y)) ◇ x)))) = z := by intro x y z; exact superpose p47 p17
  have p55 : ∀ (x y z : G), ((x ◇ x) ◇ (((y ◇ y) ◇ (y ◇ y)) ◇ ((z ◇ (x ◇ ((y ◇ y) ◇ (y ◇ y)))) ◇ (((y ◇ y) ◇ (y ◇ y)) ◇ x)))) = z := by intro x y z; exact superpose p47 p54
  have p56 : ∀ (x y : G), (((x ◇ x) ◇ (x ◇ x)) ◇ (y ◇ y)) = (((x ◇ x) ◇ (y ◇ x)) ◇ (x ◇ y)) := by intro x y; exact superpose p44 p53
  have p57 : ∀ (x y : G), (((x ◇ x) ◇ (y ◇ x)) ◇ (x ◇ y)) = (((x ◇ x) ◇ (x ◇ x)) ◇ (y ◇ y)) := by intro x y; symm; apply p56
  have p58 : ∀ (x y z : G), (((x ◇ x) ◇ (x ◇ x)) ◇ x) = ((y ◇ z) ◇ ((x ◇ (x ◇ y)) ◇ (z ◇ x))) := by intro x y z; exact superpose p45 p53
  have p59 : ∀ (x y z u w : G), ((((x ◇ x) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ (x ◇ x)) = ((((y ◇ z) ◇ ((u ◇ (x ◇ y)) ◇ (z ◇ x))) ◇ w) ◇ (((x ◇ x) ◇ u) ◇ (w ◇ (x ◇ x)))) := by intro x y z u w; exact superpose p3 p58
  have p60 : ∀ (x y z u w : G), (((x ◇ x) ◇ (x ◇ x)) ◇ (x ◇ x)) = ((((y ◇ z) ◇ ((u ◇ (x ◇ y)) ◇ (z ◇ x))) ◇ w) ◇ (((x ◇ x) ◇ u) ◇ (w ◇ (x ◇ x)))) := by intro x y z u w; exact superpose p51 p59
  have p61 : ∀ (x y z u w : G), (x ◇ x) = ((((y ◇ z) ◇ ((u ◇ (x ◇ y)) ◇ (z ◇ x))) ◇ w) ◇ (((x ◇ x) ◇ u) ◇ (w ◇ (x ◇ x)))) := by intro x y z u w; exact superpose p47 p60
  have p62 : ∀ (x y z u w : G), ((((x ◇ y) ◇ ((z ◇ (u ◇ x)) ◇ (y ◇ u))) ◇ w) ◇ (((u ◇ u) ◇ z) ◇ (w ◇ (u ◇ u)))) = (u ◇ u) := by intro x y z u w; symm; apply p61
  have p63 : ∀ (x y z : G), ((((x ◇ x) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ (x ◇ x)) = ((((y ◇ (x ◇ x)) ◇ (x ◇ x)) ◇ z) ◇ (y ◇ (z ◇ (x ◇ x)))) := by intro x y z; exact superpose p3 p58
  have p64 : ∀ (x y z : G), (((x ◇ x) ◇ (x ◇ x)) ◇ (x ◇ x)) = ((((y ◇ (x ◇ x)) ◇ (x ◇ x)) ◇ z) ◇ (y ◇ (z ◇ (x ◇ x)))) := by intro x y z; exact superpose p51 p63
  have p65 : ∀ (x y z : G), (x ◇ x) = ((((y ◇ (x ◇ x)) ◇ (x ◇ x)) ◇ z) ◇ (y ◇ (z ◇ (x ◇ x)))) := by intro x y z; exact superpose p47 p64
  have p66 : ∀ (x y z : G), ((((x ◇ (y ◇ y)) ◇ (y ◇ y)) ◇ z) ◇ (x ◇ (z ◇ (y ◇ y)))) = (y ◇ y) := by intro x y z; symm; apply p65
  have p67 : ∀ (x y : G), ((((x ◇ x) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ (x ◇ x)) = (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ (y ◇ (x ◇ x)))) := by intro x y; exact superpose p41 p58
  have p68 : ∀ (x y : G), (((x ◇ x) ◇ (x ◇ x)) ◇ (x ◇ x)) = (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ (y ◇ (x ◇ x)))) := by intro x y; exact superpose p51 p67
  have p69 : ∀ (x y : G), (x ◇ x) = (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ (y ◇ (x ◇ x)))) := by intro x y; exact superpose p47 p68
  have p70 : ∀ (x y : G), (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ (y ◇ (x ◇ x)))) = (x ◇ x) := by intro x y; symm; apply p69
  have p71 : ∀ (x y z : G), ((x ◇ x) ◇ ((x ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ ((x ◇ x) ◇ ((y ◇ z) ◇ ((x ◇ (x ◇ y)) ◇ (z ◇ x)))))) = ((x ◇ x) ◇ (x ◇ x)) := by intro x y z; exact superpose p58 p49
  have p72 : ∀ (x : G), ((x ◇ x) ◇ ((x ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ x)) = ((x ◇ x) ◇ (x ◇ x)) := by intro x; exact superpose p3 p71
  have p73 : ∀ (x y z : G), (((x ◇ x) ◇ ((y ◇ z) ◇ ((x ◇ (x ◇ y)) ◇ (z ◇ x)))) ◇ (x ◇ ((x ◇ x) ◇ (x ◇ x)))) = (((x ◇ x) ◇ (x ◇ x)) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x)))) := by intro x y z; exact superpose p58 p57
  have p74 : ∀ (x : G), (x ◇ (x ◇ ((x ◇ x) ◇ (x ◇ x)))) = (((x ◇ x) ◇ (x ◇ x)) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x)))) := by intro x; exact superpose p3 p73
  have p75 : ∀ (x : G), (x ◇ (x ◇ ((x ◇ x) ◇ (x ◇ x)))) = (((x ◇ x) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x))) := by intro x; exact superpose p51 p74
  have p76 : ∀ (x : G), (x ◇ (x ◇ ((x ◇ x) ◇ (x ◇ x)))) = ((x ◇ x) ◇ (x ◇ x)) := by intro x; exact superpose p51 p75
  have p77 : ∀ (x y z : G), (((x ◇ x) ◇ (x ◇ x)) ◇ (((y ◇ (x ◇ x)) ◇ z) ◇ ((x ◇ x) ◇ (z ◇ (x ◇ x))))) = ((x ◇ x) ◇ y) := by intro x y z; exact superpose p70 p3
  have p78 : ∀ (x y z : G), (x ◇ ((y ◇ y) ◇ (((z ◇ z) ◇ ((x ◇ (y ◇ ((z ◇ z) ◇ (z ◇ z)))) ◇ ((z ◇ z) ◇ y))) ◇ (y ◇ y)))) = (y ◇ y) := by intro x y z; exact superpose p48 p70
  have p79 : ∀ (x y : G), ((x ◇ x) ◇ ((((x ◇ x) ◇ (x ◇ x)) ◇ y) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ (y ◇ x)))) = x := by intro x y; exact superpose p76 p3
  have p80 : ∀ (x : G), ((x ◇ x) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ ((x ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ x)))) = ((x ◇ x) ◇ (x ◇ x)) := by intro x; exact superpose p76 p49
  have p81 : ∀ (x : G), ((x ◇ x) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x)))) = ((x ◇ x) ◇ (x ◇ x)) := by intro x; exact superpose p72 p80
  have p82 : ∀ (x : G), ((x ◇ x) ◇ ((x ◇ x) ◇ (x ◇ x))) = ((x ◇ x) ◇ (x ◇ x)) := by intro x; exact superpose p51 p81
  have p83 : ∀ (x : G), (x ◇ x) = ((x ◇ x) ◇ (x ◇ x)) := by intro x; exact superpose p41 p82
  have p84 : ∀ (x : G), ((x ◇ x) ◇ (x ◇ x)) = (x ◇ x) := by intro x; symm; apply p83
  have p85 : ∀ (x y : G), (((x ◇ x) ◇ (x ◇ x)) ◇ x) = (((x ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ y) ◇ ((x ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ (y ◇ x))) := by intro x y; exact superpose p76 p58
  have p86 : ∀ (x y : G), ((x ◇ x) ◇ x) = (((x ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ y) ◇ ((x ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ (y ◇ x))) := by intro x y; exact superpose p84 p85
  have p87 : ∀ (x y : G), ((x ◇ x) ◇ x) = (((x ◇ (x ◇ x)) ◇ y) ◇ ((x ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ (y ◇ x))) := by intro x y; exact superpose p84 p86
  have p88 : ∀ (x y : G), ((x ◇ x) ◇ x) = (((x ◇ (x ◇ x)) ◇ y) ◇ ((x ◇ (x ◇ x)) ◇ (y ◇ x))) := by intro x y; exact superpose p84 p87
  have p89 : ∀ (x y : G), (((x ◇ (x ◇ x)) ◇ y) ◇ ((x ◇ (x ◇ x)) ◇ (y ◇ x))) = ((x ◇ x) ◇ x) := by intro x y; symm; apply p88
  have p90 : ∀ (x y : G), (((x ◇ x) ◇ (x ◇ x)) ◇ x) = ((((x ◇ x) ◇ (x ◇ x)) ◇ y) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ (y ◇ x))) := by intro x y; exact superpose p76 p58
  have p91 : ∀ (x y : G), ((x ◇ x) ◇ x) = ((((x ◇ x) ◇ (x ◇ x)) ◇ y) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ (y ◇ x))) := by intro x y; exact superpose p84 p90
  have p92 : ∀ (x y : G), ((x ◇ x) ◇ x) = (((x ◇ x) ◇ y) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ (y ◇ x))) := by intro x y; exact superpose p84 p91
  have p93 : ∀ (x y : G), ((x ◇ x) ◇ x) = (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ (y ◇ x))) := by intro x y; exact superpose p84 p92
  have p94 : ∀ (x y : G), (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ (y ◇ x))) = ((x ◇ x) ◇ x) := by intro x y; symm; apply p93
  have p95 : ∀ (x y : G), ((x ◇ x) ◇ (((x ◇ x) ◇ y) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ (y ◇ x)))) = x := by intro x y; exact superpose p84 p79
  have p96 : ∀ (x y : G), ((x ◇ x) ◇ (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ (y ◇ x)))) = x := by intro x y; exact superpose p84 p95
  have p97 : ∀ (x : G), ((x ◇ x) ◇ ((x ◇ x) ◇ x)) = x := by intro x; exact superpose p94 p96
  have p98 : ∀ (x y z : G), (x ◇ ((y ◇ y) ◇ (((z ◇ z) ◇ ((x ◇ (y ◇ (z ◇ z))) ◇ ((z ◇ z) ◇ y))) ◇ (y ◇ y)))) = (y ◇ y) := by intro x y z; exact superpose p84 p78
  have p99 : ∀ (x y z : G), ((x ◇ x) ◇ (((y ◇ (x ◇ x)) ◇ z) ◇ ((x ◇ x) ◇ (z ◇ (x ◇ x))))) = ((x ◇ x) ◇ y) := by intro x y z; exact superpose p84 p77
  have p100 : ∀ (x y z : G), ((x ◇ x) ◇ x) = ((y ◇ z) ◇ ((x ◇ (x ◇ y)) ◇ (z ◇ x))) := by intro x y z; exact superpose p84 p58
  have p101 : ∀ (x y z : G), ((x ◇ y) ◇ ((z ◇ (z ◇ x)) ◇ (y ◇ z))) = ((z ◇ z) ◇ z) := by intro x y z; symm; apply p100
  have p102 : ∀ (x y z : G), ((x ◇ x) ◇ ((y ◇ y) ◇ ((z ◇ (x ◇ ((y ◇ y) ◇ (y ◇ y)))) ◇ (((y ◇ y) ◇ (y ◇ y)) ◇ x)))) = z := by intro x y z; exact superpose p84 p55
  have p103 : ∀ (x y z : G), ((x ◇ x) ◇ ((y ◇ y) ◇ ((z ◇ (x ◇ (y ◇ y))) ◇ (((y ◇ y) ◇ (y ◇ y)) ◇ x)))) = z := by intro x y z; exact superpose p84 p102
  have p104 : ∀ (x y z : G), ((x ◇ x) ◇ ((y ◇ y) ◇ ((z ◇ (x ◇ (y ◇ y))) ◇ ((y ◇ y) ◇ x)))) = z := by intro x y z; exact superpose p84 p103
  have p105 : ∀ (x : G), (((x ◇ x) ◇ x) ◇ (x ◇ x)) = ((x ◇ x) ◇ x) := by intro x; exact superpose p84 p94
  have p106 : ∀ (x y z : G), ((((x ◇ y) ◇ ((z ◇ (z ◇ x)) ◇ (y ◇ z))) ◇ (z ◇ z)) ◇ ((z ◇ z) ◇ z)) = (z ◇ z) := by intro x y z; exact superpose p94 p62
  have p107 : ∀ (z : G), ((((z ◇ z) ◇ z) ◇ (z ◇ z)) ◇ ((z ◇ z) ◇ z)) = (z ◇ z) := by intro z; exact superpose p101 p106
  have p108 : ∀ (x : G), (((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) = (x ◇ x) := by intro x; exact superpose p105 p107
  have p109 : ∀ (x y : G), (((x ◇ x) ◇ y) ◇ ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ (y ◇ ((x ◇ x) ◇ x)))) = ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ ((x ◇ x) ◇ x)) := by intro x y; exact superpose p108 p94
  have p110 : ∀ (x y : G), (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ (y ◇ ((x ◇ x) ◇ x)))) = ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ ((x ◇ x) ◇ x)) := by intro x y; exact superpose p108 p109
  have p111 : ∀ (x y : G), (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ (y ◇ ((x ◇ x) ◇ x)))) = ((x ◇ x) ◇ ((x ◇ x) ◇ x)) := by intro x y; exact superpose p108 p110
  have p112 : ∀ (x y : G), (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ (y ◇ ((x ◇ x) ◇ x)))) = x := by intro x y; exact superpose p97 p111
  have p113 : ∀ (x : G), (((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ ((x ◇ x) ◇ x)) ◇ ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ x))) = ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ ((x ◇ x) ◇ x)) := by intro x; exact superpose p108 p94
  have p114 : ∀ (x : G), (((x ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ x))) = ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ ((x ◇ x) ◇ x)) := by intro x; exact superpose p108 p113
  have p115 : ∀ (x : G), (x ◇ ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ x))) = ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ ((x ◇ x) ◇ x)) := by intro x; exact superpose p97 p114
  have p116 : ∀ (x : G), (x ◇ ((x ◇ x) ◇ (x ◇ x))) = ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ ((x ◇ x) ◇ x)) := by intro x; exact superpose p108 p115
  have p117 : ∀ (x : G), (x ◇ (x ◇ x)) = ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ ((x ◇ x) ◇ x)) := by intro x; exact superpose p84 p116
  have p118 : ∀ (x : G), (x ◇ (x ◇ x)) = ((x ◇ x) ◇ ((x ◇ x) ◇ x)) := by intro x; exact superpose p108 p117
  have p119 : ∀ (x : G), (x ◇ (x ◇ x)) = x := by intro x; exact superpose p97 p118
  have p120 : ∀ (x y : G), ((x ◇ y) ◇ ((x ◇ (x ◇ x)) ◇ (y ◇ x))) = ((x ◇ x) ◇ x) := by intro x y; exact superpose p119 p89
  have p121 : ∀ (x y : G), ((x ◇ y) ◇ (x ◇ (y ◇ x))) = ((x ◇ x) ◇ x) := by intro x y; exact superpose p119 p120
  have p122 : ∀ (x y : G), (((x ◇ (x ◇ x)) ◇ y) ◇ (x ◇ (y ◇ (x ◇ x)))) = (x ◇ x) := by intro x y; exact superpose p119 p66
  have p123 : ∀ (x y : G), ((x ◇ y) ◇ (x ◇ (y ◇ (x ◇ x)))) = (x ◇ x) := by intro x y; exact superpose p119 p122
  have p124 : ∀ (x y : G), ((((x ◇ (y ◇ y)) ◇ (y ◇ y)) ◇ y) ◇ (x ◇ y)) = (y ◇ y) := by intro x y; exact superpose p119 p66
  have p125 : ∀ (x : G), (x ◇ (x ◇ ((x ◇ x) ◇ x))) = ((x ◇ x) ◇ x) := by intro x; exact superpose p119 p121
  have p126 : ∀ (x : G), ((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) = (x ◇ x) := by intro x; exact superpose p105 p123
  have p127 : ∀ (x : G), ((((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ x) ◇ (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ ((x ◇ x) ◇ x))) = (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ (x ◇ ((x ◇ x) ◇ x))) := by intro x; exact superpose p125 p94
  have p128 : ∀ (x : G), (((x ◇ x) ◇ x) ◇ (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ ((x ◇ x) ◇ x))) = (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ (x ◇ ((x ◇ x) ◇ x))) := by intro x; exact superpose p126 p127
  have p129 : ∀ (x : G), (((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ ((x ◇ x) ◇ x))) = (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ (x ◇ ((x ◇ x) ◇ x))) := by intro x; exact superpose p126 p128
  have p130 : ∀ (x : G), (((x ◇ x) ◇ x) ◇ x) = (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ (x ◇ ((x ◇ x) ◇ x))) := by intro x; exact superpose p97 p129
  have p131 : ∀ (x : G), (((x ◇ x) ◇ x) ◇ x) = ((x ◇ x) ◇ (x ◇ ((x ◇ x) ◇ x))) := by intro x; exact superpose p126 p130
  have p132 : ∀ (x y : G), ((x ◇ y) ◇ ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ (x ◇ ((x ◇ x) ◇ x)))) ◇ (y ◇ ((x ◇ x) ◇ x)))) = ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ ((x ◇ x) ◇ x)) := by intro x y; exact superpose p131 p101
  have p133 : ∀ (x y : G), ((x ◇ y) ◇ (x ◇ (y ◇ ((x ◇ x) ◇ x)))) = ((((x ◇ x) ◇ x) ◇ ((x ◇ x) ◇ x)) ◇ ((x ◇ x) ◇ x)) := by intro x y; exact superpose p112 p132
  have p134 : ∀ (x y : G), ((x ◇ y) ◇ (x ◇ (y ◇ ((x ◇ x) ◇ x)))) = ((x ◇ x) ◇ ((x ◇ x) ◇ x)) := by intro x y; exact superpose p108 p133
  have p135 : ∀ (x y : G), ((x ◇ y) ◇ (x ◇ (y ◇ ((x ◇ x) ◇ x)))) = x := by intro x y; exact superpose p97 p134
  have p136 : ∀ (x y : G), ((x ◇ x) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ ((y ◇ (x ◇ x)) ◇ (x ◇ x))))) = ((x ◇ x) ◇ ((y ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ ((x ◇ x) ◇ (x ◇ x)))) := by intro x y; exact superpose p124 p99
  have p137 : ∀ (x y : G), ((x ◇ x) ◇ ((x ◇ x) ◇ ((x ◇ x) ◇ ((y ◇ (x ◇ x)) ◇ (x ◇ x))))) = ((x ◇ x) ◇ ((y ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ ((x ◇ x) ◇ (x ◇ x)))) := by intro x y; exact superpose p84 p136
  have p138 : ∀ (x y : G), ((x ◇ x) ◇ y) = ((x ◇ x) ◇ ((y ◇ ((x ◇ x) ◇ (x ◇ x))) ◇ ((x ◇ x) ◇ (x ◇ x)))) := by intro x y; exact superpose p3 p137
  have p139 : ∀ (x y : G), ((x ◇ x) ◇ y) = ((x ◇ x) ◇ ((y ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x)))) := by intro x y; exact superpose p84 p138
  have p140 : ∀ (x y : G), ((x ◇ x) ◇ y) = ((x ◇ x) ◇ ((y ◇ (x ◇ x)) ◇ (x ◇ x))) := by intro x y; exact superpose p84 p139
  have p141 : ∀ (x y : G), ((x ◇ x) ◇ ((y ◇ (x ◇ x)) ◇ (x ◇ x))) = ((x ◇ x) ◇ y) := by intro x y; symm; apply p140
  have p142 : ∀ (x y : G), ((x ◇ x) ◇ (((y ◇ (x ◇ x)) ◇ (((x ◇ (x ◇ x)) ◇ (x ◇ x)) ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x)))) = ((x ◇ x) ◇ y) := by intro x y; exact superpose p124 p99
  have p143 : ∀ (x y : G), ((x ◇ x) ◇ (((y ◇ (x ◇ x)) ◇ ((x ◇ (x ◇ x)) ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x)))) = ((x ◇ x) ◇ y) := by intro x y; exact superpose p119 p142
  have p144 : ∀ (x y : G), ((x ◇ x) ◇ (((y ◇ (x ◇ x)) ◇ (x ◇ x)) ◇ ((x ◇ x) ◇ (x ◇ x)))) = ((x ◇ x) ◇ y) := by intro x y; exact superpose p119 p143
  have p145 : ∀ (x y : G), ((x ◇ x) ◇ (((y ◇ (x ◇ x)) ◇ (x ◇ x)) ◇ (x ◇ x))) = ((x ◇ x) ◇ y) := by intro x y; exact superpose p84 p144
  have p146 : ∀ (x y : G), ((x ◇ x) ◇ (y ◇ (x ◇ x))) = ((x ◇ x) ◇ y) := by intro x y; exact superpose p141 p145
  have p147 : ∀ (x y z : G), ((x ◇ x) ◇ (((y ◇ ((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x)))) ◇ z) ◇ (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ (z ◇ ((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))))))) = (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ y) := by intro x y z; exact superpose p126 p99
  have p148 : ∀ (x y z : G), ((x ◇ x) ◇ (((y ◇ (x ◇ x)) ◇ z) ◇ (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ (z ◇ ((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))))))) = (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ y) := by intro x y z; exact superpose p126 p147
  have p149 : ∀ (x y z : G), ((x ◇ x) ◇ (((y ◇ (x ◇ x)) ◇ z) ◇ ((x ◇ x) ◇ (z ◇ ((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))))))) = (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ y) := by intro x y z; exact superpose p126 p148
  have p150 : ∀ (x y z : G), ((x ◇ x) ◇ (((y ◇ (x ◇ x)) ◇ z) ◇ ((x ◇ x) ◇ (z ◇ (x ◇ x))))) = (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ y) := by intro x y z; exact superpose p126 p149
  have p151 : ∀ (x y z : G), ((x ◇ x) ◇ (((y ◇ (x ◇ x)) ◇ z) ◇ ((x ◇ x) ◇ z))) = (((x ◇ ((x ◇ x) ◇ x)) ◇ (x ◇ ((x ◇ x) ◇ x))) ◇ y) := by intro x y z; exact superpose p146 p150
  have p152 : ∀ (x y z : G), ((x ◇ x) ◇ (((y ◇ (x ◇ x)) ◇ z) ◇ ((x ◇ x) ◇ z))) = ((x ◇ x) ◇ y) := by intro x y z; exact superpose p126 p151
  have p153 : ∀ (x y z : G), (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ ((((y ◇ (x ◇ x)) ◇ z) ◇ ((x ◇ x) ◇ (z ◇ (x ◇ x)))) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ (x ◇ x))))) = (x ◇ x) := by intro x y z; exact superpose p99 p135
  have p154 : ∀ (x y z : G), (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ ((((y ◇ (x ◇ x)) ◇ z) ◇ ((x ◇ x) ◇ z)) ◇ (((x ◇ x) ◇ (x ◇ x)) ◇ (x ◇ x))))) = (x ◇ x) := by intro x y z; exact superpose p146 p153
  have p155 : ∀ (x y z : G), (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ ((((y ◇ (x ◇ x)) ◇ z) ◇ ((x ◇ x) ◇ z)) ◇ ((x ◇ x) ◇ (x ◇ x))))) = (x ◇ x) := by intro x y z; exact superpose p84 p154
  have p156 : ∀ (x y z : G), (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ ((((y ◇ (x ◇ x)) ◇ z) ◇ ((x ◇ x) ◇ z)) ◇ (x ◇ x)))) = (x ◇ x) := by intro x y z; exact superpose p84 p155
  have p157 : ∀ (x y z : G), (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ (((y ◇ (x ◇ x)) ◇ z) ◇ ((x ◇ x) ◇ z)))) = (x ◇ x) := by intro x y z; exact superpose p146 p156
  have p158 : ∀ (x y : G), (((x ◇ x) ◇ y) ◇ ((x ◇ x) ◇ y)) = (x ◇ x) := by intro x y; exact superpose p152 p157
  have p159 : ∀ (x y z u : G), ((x ◇ x) ◇ (((((y ◇ y) ◇ (((z ◇ z) ◇ (((x ◇ x) ◇ (y ◇ (z ◇ z))) ◇ ((z ◇ z) ◇ y))) ◇ (y ◇ y))) ◇ (x ◇ x)) ◇ u) ◇ ((x ◇ x) ◇ (u ◇ (x ◇ x))))) = (y ◇ y) := by intro x y z u; exact superpose p98 p99
  have p160 : ∀ (x y z u : G), ((x ◇ x) ◇ (((((y ◇ y) ◇ ((z ◇ z) ◇ (((x ◇ x) ◇ (y ◇ (z ◇ z))) ◇ ((z ◇ z) ◇ y)))) ◇ (x ◇ x)) ◇ u) ◇ ((x ◇ x) ◇ (u ◇ (x ◇ x))))) = (y ◇ y) := by intro x y z u; exact superpose p146 p159
  have p161 : ∀ (x u y : G), ((x ◇ x) ◇ ((((x ◇ x) ◇ (x ◇ x)) ◇ u) ◇ ((x ◇ x) ◇ (u ◇ (x ◇ x))))) = (y ◇ y) := by intro x u y; exact superpose p104 p160
  have p162 : ∀ (x u y : G), ((x ◇ x) ◇ (((x ◇ x) ◇ u) ◇ ((x ◇ x) ◇ (u ◇ (x ◇ x))))) = (y ◇ y) := by intro x u y; exact superpose p84 p161
  have p163 : ∀ (x u y : G), ((x ◇ x) ◇ (((x ◇ x) ◇ u) ◇ ((x ◇ x) ◇ u))) = (y ◇ y) := by intro x u y; exact superpose p146 p162
  have p164 : ∀ (x y : G), ((x ◇ x) ◇ (x ◇ x)) = (y ◇ y) := by intro x y; exact superpose p158 p163
  have p165 : ∀ (x y : G), (x ◇ x) = (y ◇ y) := by intro x y; exact superpose p84 p164
  exact p165

private def ward71557731 {G : Type*} [Magma G]
    (h : Equation71557731 G) (same : Equation40 G) (e : G) : Ward G := by
  have p2 : ∀ (x y z u : G), x = ((y ◇ y) ◇ ((z ◇ u) ◇ ((x ◇ (y ◇ z)) ◇ (u ◇ y)))) := h
  have p3 : ∀ (x y z u : G), ((x ◇ x) ◇ ((y ◇ z) ◇ ((u ◇ (x ◇ y)) ◇ (z ◇ x)))) = u := by intro x y z u; symm; apply p2
  have p4 : ∀ (x y : G), (x ◇ x) = (y ◇ y) := same
  have p6 : ∀ (x y z u w : G), ((x ◇ x) ◇ ((y ◇ z) ◇ ((u ◇ (w ◇ y)) ◇ (z ◇ w)))) = u := by intro x y z u w; exact superpose p4 p3
  have p8 : ∀ (x y z u w : G), ((x ◇ x) ◇ ((y ◇ y) ◇ ((z ◇ (u ◇ w)) ◇ (w ◇ u)))) = z := by intro x y z u w; exact superpose p4 p6
  have p9 : ∀ (x y z u w : G), ((x ◇ x) ◇ ((y ◇ z) ◇ ((u ◇ u) ◇ (z ◇ w)))) = (w ◇ y) := by intro x y z u w; exact superpose p4 p6
  have p11 : ∀ (x y z u w : G), ((x ◇ x) ◇ ((y ◇ y) ◇ ((z ◇ (u ◇ u)) ◇ (w ◇ w)))) = z := by intro x y z u w; exact superpose p4 p8
  have p12 : ∀ (x y z u : G), ((x ◇ x) ◇ y) = ((z ◇ u) ◇ (y ◇ (u ◇ z))) := by intro x y z u; exact superpose p8 p6
  have p13 : ∀ (x y z u : G), ((x ◇ y) ◇ (z ◇ (y ◇ x))) = ((u ◇ u) ◇ z) := by intro x y z u; symm; apply p12
  have p16 : ∀ (x y z u : G), ((x ◇ y) ◇ (z ◇ z)) = ((u ◇ u) ◇ (y ◇ x)) := by intro x y z u; exact superpose p4 p13
  have p17 : ∀ (x y z u : G), ((x ◇ x) ◇ ((y ◇ y) ◇ (z ◇ (u ◇ u)))) = z := by intro x y z u; exact superpose p13 p6
  have p18 : ∀ (x y : G), (x ◇ (y ◇ y)) = x := by intro x y; exact superpose p17 p11
  have p20 : ∀ (x y u : G), (x ◇ y) = ((u ◇ u) ◇ (y ◇ x)) := by intro x y u; exact superpose p18 p16
  have p21 : ∀ (x y z : G), ((x ◇ x) ◇ (y ◇ z)) = (z ◇ y) := by intro x y z; symm; apply p20
  have p25 : ∀ (x y z u : G), (((x ◇ x) ◇ (y ◇ z)) ◇ (u ◇ y)) = (z ◇ u) := by intro x y z u; exact superpose p21 p9
  refine ⟨e ◇ e, fun a => p18 a e, fun a => same a e, ?_⟩
  intro a b c
  simpa only [p21] using p25 e c a b

theorem Equation71557731_implies_Equation42323216 (G : Type*) [Magma G]
    (h : Equation71557731 G) : Equation42323216 G := by
  intro x y z
  let W := ward71557731 h (squares71557731 h) y
  normalize_ward W

end HNAllLaws

#print axioms HNAllLaws.Equation71557731_implies_Equation42323216
