import equational_theories.HNAllLaws.Laws
import equational_theories.Superposition

namespace HNAllLaws.Middle

private theorem certificate102744082 {G : Type*} [Magma G] (h : Equation102744082 G)
    (sq : G → G) (hsq : ∀ x, sq x = x ◇ x) :
    (∀ x y : G, x ◇ sq y = x) ∧
    (∀ x y : G, sq x ◇ sq y = sq y) ∧
    (∀ x y z u : G, sq x ◇ ((sq y ◇ z) ◇ (u ◇ z)) = u) := by
  have p2 : ∀ (x : G), (sq x) = (x ◇ x) := hsq
  have p3 : ∀ (x : G), (x ◇ x) = (sq x) := by intro x; symm; apply p2
  have p4 : ∀ (x y z u : G), x = (((y ◇ y) ◇ ((x ◇ z) ◇ x)) ◇ ((z ◇ u) ◇ (x ◇ u))) := h
  have p5 : ∀ (x y z u : G), x = (((sq y) ◇ ((x ◇ z) ◇ x)) ◇ ((z ◇ u) ◇ (x ◇ u))) := by intro x y z u; exact superpose p3 p4
  have p6 : ∀ (x y z u : G), (((sq x) ◇ ((y ◇ z) ◇ y)) ◇ ((z ◇ u) ◇ (y ◇ u))) = y := by intro x y z u; symm; apply p5
  have p10 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ ((y ◇ z) ◇ (y ◇ z))) = y := by intro x y z; exact superpose p3 p6
  have p11 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ (sq (y ◇ z))) = y := by intro x y z; exact superpose p3 p10
  have p12 : ∀ (x y z : G), (((sq x) ◇ ((y ◇ z) ◇ y)) ◇ ((sq z) ◇ (y ◇ z))) = y := by intro x y z; exact superpose p3 p6
  have p13 : ∀ (x y z : G), (((sq x) ◇ ((y ◇ z) ◇ y)) ◇ ((z ◇ y) ◇ (sq y))) = y := by intro x y z; exact superpose p3 p6
  have p14 : ∀ (x y z u w v5 : G), (((sq x) ◇ ((y ◇ ((sq z) ◇ ((u ◇ w) ◇ u))) ◇ y)) ◇ (u ◇ (y ◇ ((w ◇ v5) ◇ (u ◇ v5))))) = y := by intro x y z u w v5; exact superpose p6 p6
  have p16 : ∀ (x y : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ (sq (sq y))) = y := by intro x y; exact superpose p3 p11
  have p17 : ∀ (x y z u : G), (((sq x) ◇ y) ◇ ((((sq y) ◇ y) ◇ z) ◇ ((sq (y ◇ u)) ◇ z))) = (sq (y ◇ u)) := by intro x y z u; exact superpose p11 p6
  have p18 : ∀ (x y z u w : G), (((sq x) ◇ ((y ◇ ((sq z) ◇ ((sq u) ◇ u))) ◇ y)) ◇ (u ◇ (y ◇ (sq (u ◇ w))))) = y := by intro x y z u w; exact superpose p11 p6
  have p19 : ∀ (x y z u : G), (((sq x) ◇ ((sq ((sq y) ◇ ((z ◇ u) ◇ z))) ◇ ((sq y) ◇ ((z ◇ u) ◇ z)))) ◇ (sq z)) = ((sq y) ◇ ((z ◇ u) ◇ z)) := by intro x y z u; exact superpose p6 p11
  have p20 : ∀ (x y z : G), (((sq x) ◇ ((sq ((sq y) ◇ ((sq z) ◇ z))) ◇ ((sq y) ◇ ((sq z) ◇ z)))) ◇ (sq z)) = ((sq y) ◇ ((sq z) ◇ z)) := by intro x y z; exact superpose p11 p11
  have p21 : ∀ (x y z u : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ (((sq (sq y)) ◇ u) ◇ (((sq z) ◇ ((sq y) ◇ y)) ◇ u))) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z u; exact superpose p16 p6
  have p22 : ∀ (x y z : G), (((sq x) ◇ y) ◇ ((((sq y) ◇ y) ◇ z) ◇ ((sq (sq y)) ◇ z))) = (sq (sq y)) := by intro x y z; exact superpose p16 p6
  have p23 : ∀ (x y z u : G), (((sq x) ◇ ((y ◇ ((sq z) ◇ ((sq u) ◇ u))) ◇ y)) ◇ (u ◇ (y ◇ (sq (sq u))))) = y := by intro x y z u; exact superpose p16 p6
  have p24 : ∀ (x y z u : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ ((sq (sq (y ◇ u))) ◇ (((sq z) ◇ ((sq y) ◇ y)) ◇ (sq (y ◇ u))))) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z u; exact superpose p11 p12
  have p25 : ∀ (x y z u : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ ((sq (sq (y ◇ u))) ◇ y)) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z u; exact superpose p11 p24
  have p26 : ∀ (x y z : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ ((sq (sq (sq y))) ◇ (((sq z) ◇ ((sq y) ◇ y)) ◇ (sq (sq y))))) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z; exact superpose p16 p12
  have p27 : ∀ (x y z : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ ((sq (sq (sq y))) ◇ y)) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z; exact superpose p16 p26
  have p28 : ∀ (x y : G), (((sq x) ◇ y) ◇ ((sq ((sq y) ◇ y)) ◇ ((sq (sq y)) ◇ ((sq y) ◇ y)))) = (sq (sq y)) := by intro x y; exact superpose p16 p12
  have p29 : ∀ (x y z : G), (((sq x) ◇ y) ◇ ((((sq y) ◇ y) ◇ (sq (y ◇ z))) ◇ (sq (sq (y ◇ z))))) = (sq (y ◇ z)) := by intro x y z; exact superpose p11 p13
  have p30 : ∀ (x y : G), (((sq x) ◇ y) ◇ ((((sq y) ◇ y) ◇ (sq (sq y))) ◇ (sq (sq (sq y))))) = (sq (sq y)) := by intro x y; exact superpose p16 p13
  have p31 : ∀ (x y : G), ((sq (sq x)) ◇ ((((sq (sq x)) ◇ (sq x)) ◇ y) ◇ ((sq (sq (sq x))) ◇ y))) = (sq (sq (sq x))) := by intro x y; exact superpose p3 p22
  have p32 : ∀ (x y z : G), (((sq x) ◇ ((sq ((sq y) ◇ z)) ◇ ((sq y) ◇ z))) ◇ (sq (sq (sq z)))) = ((sq y) ◇ z) := by intro x y z; exact superpose p22 p11
  have p33 : ∀ (x y z : G), (((sq x) ◇ ((y ◇ z) ◇ y)) ◇ (y ◇ ((sq (sq ((y ◇ z) ◇ y))) ◇ ((sq z) ◇ (y ◇ z))))) = (sq (sq ((y ◇ z) ◇ y))) := by intro x y z; exact superpose p12 p22
  have p34 : ∀ (x y z u : G), (((sq x) ◇ ((((sq y) ◇ z) ◇ ((sq u) ◇ (((sq (sq z)) ◇ ((sq z) ◇ z)) ◇ (sq (sq z))))) ◇ ((sq y) ◇ z))) ◇ ((sq (sq z)) ◇ (sq (sq z)))) = ((sq y) ◇ z) := by intro x y z u; exact superpose p22 p14
  have p35 : ∀ (x y z u : G), (((sq x) ◇ ((((sq y) ◇ z) ◇ ((sq u) ◇ z)) ◇ ((sq y) ◇ z))) ◇ ((sq (sq z)) ◇ (sq (sq z)))) = ((sq y) ◇ z) := by intro x y z u; exact superpose p16 p34
  have p36 : ∀ (x y z u : G), (((sq x) ◇ ((((sq y) ◇ z) ◇ ((sq u) ◇ z)) ◇ ((sq y) ◇ z))) ◇ (sq (sq (sq z)))) = ((sq y) ◇ z) := by intro x y z u; exact superpose p3 p35
  have p37 : ∀ (x y z : G), (((sq x) ◇ y) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ ((((sq y) ◇ y) ◇ z) ◇ ((sq (sq y)) ◇ z))))) = (sq (sq y)) := by intro x y z; exact superpose p22 p22
  have p38 : ∀ (x : G), ((sq (sq x)) ◇ ((((sq (sq x)) ◇ (sq x)) ◇ (sq (sq (sq x)))) ◇ (sq (sq (sq (sq x)))))) = (sq (sq (sq x))) := by intro x; exact superpose p3 p30
  have p39 : ∀ (x y : G), (((sq x) ◇ y) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ ((((sq y) ◇ y) ◇ (sq (sq y))) ◇ (sq (sq (sq y))))))) = (sq (sq y)) := by intro x y; exact superpose p30 p22
  have p40 : ∀ (x y z : G), ((sq (sq x)) ◇ ((((sq (sq x)) ◇ (sq x)) ◇ y) ◇ ((sq ((sq x) ◇ z)) ◇ y))) = (sq ((sq x) ◇ z)) := by intro x y z; exact superpose p3 p17
  have p41 : ∀ (x y z u w v5 : G), (((sq x) ◇ ((sq (y ◇ z)) ◇ ((sq u) ◇ y))) ◇ ((((((sq y) ◇ y) ◇ w) ◇ ((sq (y ◇ z)) ◇ w)) ◇ v5) ◇ (((sq u) ◇ y) ◇ v5))) = ((sq u) ◇ y) := by intro x y z u w v5; exact superpose p17 p6
  have p42 : ∀ (x y z u : G), (((sq x) ◇ ((sq ((sq y) ◇ z)) ◇ ((sq y) ◇ z))) ◇ (sq (sq (z ◇ u)))) = ((sq y) ◇ z) := by intro x y z u; exact superpose p17 p11
  have p43 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ (y ◇ ((sq (((sq y) ◇ y) ◇ z)) ◇ (sq (sq y))))) = (sq (((sq y) ◇ y) ◇ z)) := by intro x y z; exact superpose p16 p17
  have p44 : ∀ (x y z u : G), (((sq x) ◇ y) ◇ ((sq (y ◇ z)) ◇ ((sq (sq y)) ◇ ((((sq y) ◇ y) ◇ u) ◇ ((sq (y ◇ z)) ◇ u))))) = (sq (sq y)) := by intro x y z u; exact superpose p17 p22
  have p45 : ∀ (x : G), ((sq (sq x)) ◇ ((sq ((sq (sq x)) ◇ (sq x))) ◇ ((sq (sq (sq x))) ◇ ((sq (sq x)) ◇ (sq x))))) = (sq (sq (sq x))) := by intro x; exact superpose p3 p28
  have p46 : ∀ (x y : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ (y ◇ ((sq (sq (sq y))) ◇ (sq (sq y))))) = (sq (sq (sq y))) := by intro x y; exact superpose p32 p23
  have p47 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ ((sq y) ◇ (sq y)))) ◇ (sq (sq ((sq y) ◇ z)))) = ((sq y) ◇ (sq y)) := by intro x y z; exact superpose p3 p42
  have p48 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ (sq (sq ((sq y) ◇ z)))) = ((sq y) ◇ (sq y)) := by intro x y z; exact superpose p3 p47
  have p49 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ (sq (sq ((sq y) ◇ z)))) = (sq (sq y)) := by intro x y z; exact superpose p3 p48
  have p50 : ∀ (x y z u w : G), (((sq x) ◇ ((sq ((sq y) ◇ ((sq z) ◇ u))) ◇ ((sq y) ◇ ((sq z) ◇ u)))) ◇ (sq (sq (sq (u ◇ w))))) = ((sq y) ◇ ((sq z) ◇ u)) := by intro x y z u w; exact superpose p17 p42
  have p51 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ ((((sq (sq (sq y))) ◇ (sq (sq y))) ◇ (sq (sq ((sq y) ◇ z)))) ◇ (sq (sq (sq ((sq y) ◇ z)))))) = (sq (sq ((sq y) ◇ z))) := by intro x y z; exact superpose p49 p13
  have p52 : ∀ (x y z u : G), (((sq x) ◇ (((sq y) ◇ ((sq z) ◇ ((sq ((sq u) ◇ ((sq y) ◇ y))) ◇ ((sq u) ◇ ((sq y) ◇ y))))) ◇ (sq y))) ◇ (((sq u) ◇ ((sq y) ◇ y)) ◇ (sq (sq y)))) = (sq y) := by intro x y z u; exact superpose p20 p13
  have p53 : ∀ (x y z u : G), (((sq x) ◇ (((sq y) ◇ ((sq z) ◇ ((sq ((sq u) ◇ ((sq y) ◇ y))) ◇ ((sq u) ◇ ((sq y) ◇ y))))) ◇ (sq y))) ◇ y) = (sq y) := by intro x y z u; exact superpose p16 p52
  have p54 : ∀ (x y z : G), (((sq x) ◇ ((sq ((sq y) ◇ y)) ◇ ((sq y) ◇ y))) ◇ (((sq y) ◇ y) ◇ ((sq y) ◇ (sq (((sq y) ◇ y) ◇ z))))) = (sq y) := by intro x y z; exact superpose p20 p18
  have p55 : ∀ (x y : G), ((sq (sq x)) ◇ ((((sq (sq x)) ◇ (sq x)) ◇ (sq ((sq x) ◇ y))) ◇ (sq (sq ((sq x) ◇ y))))) = (sq ((sq x) ◇ y)) := by intro x y; exact superpose p3 p29
  have p56 : ∀ (x y z : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ (((sq (sq y)) ◇ (y ◇ ((sq (sq (sq y))) ◇ (sq (sq y))))) ◇ (sq (sq (sq y))))) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z; exact superpose p46 p21
  have p57 : ∀ (x y z u w : G), (((sq x) ◇ ((y ◇ ((sq z) ◇ (u ◇ ((sq w) ◇ ((sq u) ◇ u))))) ◇ y)) ◇ (((sq w) ◇ ((sq u) ◇ u)) ◇ (y ◇ ((sq (sq (sq u))) ◇ u)))) = y := by intro x y z u w; exact superpose p27 p6
  have p58 : ∀ (x y z : G), (((sq x) ◇ ((((sq y) ◇ (sq z)) ◇ (sq (sq z))) ◇ ((sq y) ◇ (sq z)))) ◇ (sq (sq (sq (sq z))))) = ((sq y) ◇ (sq z)) := by intro x y z; exact superpose p3 p36
  have p59 : ∀ (x y z : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq x))) ◇ (sq (sq x))) ◇ (sq (sq ((sq x) ◇ y)))) ◇ (sq (sq ((sq (sq x)) ◇ ((((sq (sq x)) ◇ (sq x)) ◇ z) ◇ ((sq ((sq x) ◇ y)) ◇ z))))))) = (sq ((sq (sq x)) ◇ ((((sq (sq x)) ◇ (sq x)) ◇ z) ◇ ((sq ((sq x) ◇ y)) ◇ z)))) := by intro x y z; exact superpose p40 p55
  have p60 : ∀ (x y z : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq x))) ◇ (sq (sq x))) ◇ (sq (sq ((sq x) ◇ y)))) ◇ (sq (sq (sq ((sq x) ◇ y)))))) = (sq ((sq (sq x)) ◇ ((((sq (sq x)) ◇ (sq x)) ◇ z) ◇ ((sq ((sq x) ◇ y)) ◇ z)))) := by intro x y z; exact superpose p40 p59
  have p61 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq x))) ◇ (sq (sq x))) ◇ (sq (sq ((sq x) ◇ y)))) ◇ (sq (sq (sq ((sq x) ◇ y)))))) = (sq (sq ((sq x) ◇ y))) := by intro x y; exact superpose p40 p60
  have p62 : ∀ (x y : G), (((sq x) ◇ ((sq ((sq y) ◇ y)) ◇ ((sq y) ◇ y))) ◇ (((sq y) ◇ y) ◇ ((sq y) ◇ (sq (sq (sq y)))))) = (sq y) := by intro x y; exact superpose p22 p54
  have p63 : ∀ (x y z u w : G), (((sq x) ◇ ((sq ((sq y) ◇ (sq (sq z)))) ◇ ((sq y) ◇ (((sq z) ◇ (((sq (sq z)) ◇ ((sq u) ◇ ((sq ((sq w) ◇ ((sq (sq z)) ◇ (sq z)))) ◇ ((sq w) ◇ ((sq (sq z)) ◇ (sq z)))))) ◇ (sq (sq z)))) ◇ (sq z))))) ◇ (sq (sq z))) = ((sq y) ◇ (((sq z) ◇ (((sq (sq z)) ◇ ((sq u) ◇ ((sq ((sq w) ◇ ((sq (sq z)) ◇ (sq z)))) ◇ ((sq w) ◇ ((sq (sq z)) ◇ (sq z)))))) ◇ (sq (sq z)))) ◇ (sq z))) := by intro x y z u w; exact superpose p53 p19
  have p64 : ∀ (x y z u w : G), (((sq x) ◇ ((sq ((sq y) ◇ (sq (sq z)))) ◇ ((sq y) ◇ (sq (sq z))))) ◇ (sq (sq z))) = ((sq y) ◇ (((sq z) ◇ (((sq (sq z)) ◇ ((sq u) ◇ ((sq ((sq w) ◇ ((sq (sq z)) ◇ (sq z)))) ◇ ((sq w) ◇ ((sq (sq z)) ◇ (sq z)))))) ◇ (sq (sq z)))) ◇ (sq z))) := by intro x y z u w; exact superpose p53 p63
  have p65 : ∀ (x y z : G), (((sq x) ◇ ((sq ((sq y) ◇ (sq (sq z)))) ◇ ((sq y) ◇ (sq (sq z))))) ◇ (sq (sq z))) = ((sq y) ◇ (sq (sq z))) := by intro x y z; exact superpose p53 p64
  have p66 : ∀ (x y : G), (((sq x) ◇ ((sq (sq (sq (sq y)))) ◇ ((sq (sq y)) ◇ (sq (sq y))))) ◇ (sq (sq y))) = ((sq (sq y)) ◇ (sq (sq y))) := by intro x y; exact superpose p3 p65
  have p67 : ∀ (x y : G), (((sq x) ◇ ((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y))))) ◇ (sq (sq y))) = ((sq (sq y)) ◇ (sq (sq y))) := by intro x y; exact superpose p3 p66
  have p68 : ∀ (x y : G), (((sq x) ◇ ((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y))))) ◇ (sq (sq y))) = (sq (sq (sq y))) := by intro x y; exact superpose p3 p67
  have p69 : ∀ (x y z : G), (((sq x) ◇ (sq (sq (sq y)))) ◇ ((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ z) ◇ ((sq (sq y)) ◇ z))) = (sq (sq y)) := by intro x y z; exact superpose p68 p6
  have p70 : ∀ (x y : G), ((sq (sq (sq (sq x)))) ◇ ((((sq (sq (sq (sq x)))) ◇ (sq (sq (sq x)))) ◇ y) ◇ ((sq (sq x)) ◇ y))) = (sq (sq x)) := by intro x y; exact superpose p3 p69
  have p71 : ∀ (x : G), ((sq (sq (sq (sq x)))) ◇ ((((sq (sq (sq (sq x)))) ◇ (sq (sq (sq x)))) ◇ (sq (sq x))) ◇ (sq (sq (sq x))))) = (sq (sq x)) := by intro x; exact superpose p3 p70
  have p72 : ∀ (x y z : G), (((sq x) ◇ (((sq (sq (sq (sq y)))) ◇ ((sq z) ◇ (((sq (sq y)) ◇ ((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y))))) ◇ (sq (sq y))))) ◇ (sq (sq (sq (sq y)))))) ◇ ((sq (sq y)) ◇ (sq (sq y)))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p70 p14
  have p73 : ∀ (x y z : G), (((sq x) ◇ (((sq (sq (sq (sq y)))) ◇ ((sq z) ◇ (sq (sq (sq y))))) ◇ (sq (sq (sq (sq y)))))) ◇ ((sq (sq y)) ◇ (sq (sq y)))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p68 p72
  have p74 : ∀ (x y z : G), (((sq x) ◇ (((sq (sq (sq (sq y)))) ◇ ((sq z) ◇ (sq (sq (sq y))))) ◇ (sq (sq (sq (sq y)))))) ◇ (sq (sq (sq y)))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p3 p73
  have p75 : ∀ (x y : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq (sq y)))) ◇ ((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y))))))) ◇ (sq (sq (sq ((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))))))) = ((sq (sq (sq (sq y)))) ◇ ((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y))))) := by intro x y; exact superpose p71 p32
  have p76 : ∀ (x y : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ (sq (sq (sq ((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))))))) = ((sq (sq (sq (sq y)))) ◇ ((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y))))) := by intro x y; exact superpose p71 p75
  have p77 : ∀ (x y : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ (sq (sq (sq ((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))))))) = (sq (sq y)) := by intro x y; exact superpose p71 p76
  have p78 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq (sq y)))) ◇ ((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y))))))) ◇ (sq (sq (((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ z)))) = ((sq (sq (sq (sq y)))) ◇ ((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y))))) := by intro x y z; exact superpose p71 p42
  have p79 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ (sq (sq (((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ z)))) = ((sq (sq (sq (sq y)))) ◇ ((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y))))) := by intro x y z; exact superpose p71 p78
  have p80 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ (sq (sq (((((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ z)))) = (sq (sq y)) := by intro x y z; exact superpose p71 p79
  have p81 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq (sq (sq y)))) ◇ ((sq (sq y)) ◇ ((sq ((sq (sq y)) ◇ (sq y))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq y)) ◇ (sq y))))))) ◇ (sq (sq (sq (((sq (sq (sq y))) ◇ ((sq (sq y)) ◇ (sq y))) ◇ z))))) = ((sq (sq y)) ◇ ((sq ((sq (sq y)) ◇ (sq y))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq y)) ◇ (sq y))))) := by intro x y z; exact superpose p45 p50
  have p82 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y))))) ◇ (sq (sq (sq (((sq (sq (sq y))) ◇ ((sq (sq y)) ◇ (sq y))) ◇ z))))) = ((sq (sq y)) ◇ ((sq ((sq (sq y)) ◇ (sq y))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq y)) ◇ (sq y))))) := by intro x y z; exact superpose p45 p81
  have p83 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y))))) ◇ (sq (sq (sq (((sq (sq (sq y))) ◇ ((sq (sq y)) ◇ (sq y))) ◇ z))))) = (sq (sq (sq y))) := by intro x y z; exact superpose p45 p82
  have p84 : ∀ (x y : G), (((sq x) ◇ ((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y))))) ◇ (sq (sq (sq (sq y))))) = (sq (sq (sq y))) := by intro x y; exact superpose p11 p83
  have p85 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p84 p74
  have p86 : ∀ (x : G), ((sq (sq (sq (sq x)))) ◇ (sq (sq (sq x)))) = (sq (sq (sq (sq x)))) := by intro x; exact superpose p3 p85
  have p87 : ∀ (x y : G), (((sq x) ◇ ((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq (sq (sq y))))) ◇ (sq (sq (sq (sq (sq y)))))))) = (sq (((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y))))) := by intro x y; exact superpose p85 p43
  have p88 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq (sq (sq y))))) ◇ (sq (sq (sq (sq (sq y)))))))) = (sq (((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y))))) := by intro x y; exact superpose p86 p87
  have p89 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq (sq (sq (sq y)))))))) = (sq (((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y))))) := by intro x y; exact superpose p3 p88
  have p90 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq (sq (sq (sq y)))))))) = (sq ((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y))))) := by intro x y; exact superpose p86 p89
  have p91 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq (sq (sq (sq y)))))))) = (sq (sq (sq (sq (sq y))))) := by intro x y; exact superpose p86 p90
  have p92 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (((sq (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y)))))) ◇ ((sq (sq (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq y)))))))) = (sq (sq (((sq (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y)))))) := by intro x y; exact superpose p85 p33
  have p93 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq ((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))))) ◇ ((sq (sq (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq y)))))))) = (sq (sq (((sq (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y)))))) := by intro x y; exact superpose p3 p92
  have p94 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq (sq (sq (sq y)))))) ◇ ((sq (sq (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq y)))))))) = (sq (sq (((sq (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y)))))) := by intro x y; exact superpose p86 p93
  have p95 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq (sq (sq (sq y)))))) ◇ ((sq (sq (sq (sq y)))) ◇ (sq (sq (sq (sq y)))))))) = (sq (sq (((sq (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y)))))) := by intro x y; exact superpose p3 p94
  have p96 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq (sq (sq (sq y)))))) ◇ (sq (sq (sq (sq (sq y)))))))) = (sq (sq (((sq (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y)))))) := by intro x y; exact superpose p3 p95
  have p97 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq (sq (sq (sq y)))))))) = (sq (sq (((sq (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y)))))) := by intro x y; exact superpose p86 p96
  have p98 : ∀ (y : G), (sq (sq (sq (sq (sq y))))) = (sq (sq (((sq (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y)))))) := by intro y; exact superpose p91 p97
  have p99 : ∀ (y : G), (sq (sq (sq (sq (sq y))))) = (sq (sq ((sq (sq (sq (sq y)))) ◇ (sq (sq (sq y)))))) := by intro y; exact superpose p3 p98
  have p100 : ∀ (y : G), (sq (sq (sq (sq (sq y))))) = (sq (sq (sq (sq (sq (sq y)))))) := by intro y; exact superpose p86 p99
  have p101 : ∀ (x : G), (sq (sq (sq (sq (sq (sq x)))))) = (sq (sq (sq (sq (sq x))))) := by intro x; symm; apply p100
  have p102 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq (sq y))))) ◇ (sq (sq (sq (sq y))))) = (sq (sq (sq y))) := by intro x y; exact superpose p86 p84
  have p103 : ∀ (x : G), (sq (sq (sq (sq (sq x))))) = (sq (sq (sq x))) := by intro x; exact superpose p85 p102
  have p104 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ (sq (sq ((((sq (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ z)))) = (sq (sq y)) := by intro x y z; exact superpose p86 p80
  have p105 : ∀ (x y : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ (sq (sq (sq (((sq (sq (sq (sq y)))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))))))) = (sq (sq y)) := by intro x y; exact superpose p86 p77
  have p106 : ∀ (x : G), (sq (sq (sq (sq x)))) = (sq (sq (sq (sq (sq x))))) := by intro x; exact superpose p103 p101
  have p107 : ∀ (x : G), (sq (sq (sq (sq x)))) = (sq (sq (sq x))) := by intro x; exact superpose p103 p106
  have p108 : ∀ (x y : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ (sq (sq (sq (((sq (sq (sq y))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))))))) = (sq (sq y)) := by intro x y; exact superpose p107 p105
  have p109 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ (sq (sq ((((sq (sq (sq y))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ z)))) = (sq (sq y)) := by intro x y z; exact superpose p107 p104
  have p110 : ∀ (x y z : G), (((sq x) ◇ ((((sq y) ◇ (sq z)) ◇ (sq (sq z))) ◇ ((sq y) ◇ (sq z)))) ◇ (sq (sq (sq z)))) = ((sq y) ◇ (sq z)) := by intro x y z; exact superpose p107 p58
  have p111 : ∀ (x : G), ((sq (sq x)) ◇ ((((sq (sq x)) ◇ (sq x)) ◇ (sq (sq (sq x)))) ◇ (sq (sq (sq x))))) = (sq (sq (sq x))) := by intro x; exact superpose p107 p38
  have p112 : ∀ (x y z : G), (((sq x) ◇ ((sq ((sq y) ◇ (sq (sq z)))) ◇ ((sq y) ◇ (sq (sq z))))) ◇ (sq (sq (sq (sq z))))) = ((sq y) ◇ (sq (sq z))) := by intro x y z; exact superpose p107 p32
  have p113 : ∀ (x y z : G), (((sq x) ◇ ((sq ((sq y) ◇ (sq (sq z)))) ◇ ((sq y) ◇ (sq (sq z))))) ◇ (sq (sq (sq z)))) = ((sq y) ◇ (sq (sq z))) := by intro x y z; exact superpose p107 p112
  have p114 : ∀ (x y : G), ((sq (sq (sq (sq x)))) ◇ ((((sq (sq (sq (sq (sq x))))) ◇ (sq (sq (sq (sq x))))) ◇ y) ◇ ((sq (sq (sq (sq (sq (sq x)))))) ◇ y))) = (sq (sq (sq (sq (sq (sq x)))))) := by intro x y; exact superpose p107 p31
  have p115 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq (sq (sq x))))) ◇ (sq (sq (sq (sq x))))) ◇ y) ◇ ((sq (sq (sq (sq (sq (sq x)))))) ◇ y))) = (sq (sq (sq (sq (sq (sq x)))))) := by intro x y; exact superpose p107 p114
  have p116 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq (sq x)))) ◇ (sq (sq (sq (sq x))))) ◇ y) ◇ ((sq (sq (sq (sq (sq (sq x)))))) ◇ y))) = (sq (sq (sq (sq (sq (sq x)))))) := by intro x y; exact superpose p107 p115
  have p117 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq x))) ◇ (sq (sq (sq (sq x))))) ◇ y) ◇ ((sq (sq (sq (sq (sq (sq x)))))) ◇ y))) = (sq (sq (sq (sq (sq (sq x)))))) := by intro x y; exact superpose p107 p116
  have p118 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq x))) ◇ (sq (sq (sq x)))) ◇ y) ◇ ((sq (sq (sq (sq (sq (sq x)))))) ◇ y))) = (sq (sq (sq (sq (sq (sq x)))))) := by intro x y; exact superpose p107 p117
  have p119 : ∀ (x y : G), ((sq (sq (sq x))) ◇ (((sq (sq (sq (sq x)))) ◇ y) ◇ ((sq (sq (sq (sq (sq (sq x)))))) ◇ y))) = (sq (sq (sq (sq (sq (sq x)))))) := by intro x y; exact superpose p3 p118
  have p120 : ∀ (x y : G), ((sq (sq (sq x))) ◇ (((sq (sq (sq x))) ◇ y) ◇ ((sq (sq (sq (sq (sq (sq x)))))) ◇ y))) = (sq (sq (sq (sq (sq (sq x)))))) := by intro x y; exact superpose p107 p119
  have p121 : ∀ (x y : G), ((sq (sq (sq x))) ◇ (((sq (sq (sq x))) ◇ y) ◇ ((sq (sq (sq (sq (sq x))))) ◇ y))) = (sq (sq (sq (sq (sq (sq x)))))) := by intro x y; exact superpose p107 p120
  have p122 : ∀ (x y : G), ((sq (sq (sq x))) ◇ (((sq (sq (sq x))) ◇ y) ◇ ((sq (sq (sq (sq x)))) ◇ y))) = (sq (sq (sq (sq (sq (sq x)))))) := by intro x y; exact superpose p107 p121
  have p123 : ∀ (x y : G), ((sq (sq (sq x))) ◇ (((sq (sq (sq x))) ◇ y) ◇ ((sq (sq (sq x))) ◇ y))) = (sq (sq (sq (sq (sq (sq x)))))) := by intro x y; exact superpose p107 p122
  have p124 : ∀ (x y : G), ((sq (sq (sq x))) ◇ (sq ((sq (sq (sq x))) ◇ y))) = (sq (sq (sq (sq (sq (sq x)))))) := by intro x y; exact superpose p3 p123
  have p125 : ∀ (x y : G), ((sq (sq (sq x))) ◇ (sq ((sq (sq (sq x))) ◇ y))) = (sq (sq (sq (sq (sq x))))) := by intro x y; exact superpose p107 p124
  have p126 : ∀ (x y : G), ((sq (sq (sq x))) ◇ (sq ((sq (sq (sq x))) ◇ y))) = (sq (sq (sq (sq x)))) := by intro x y; exact superpose p107 p125
  have p127 : ∀ (x y : G), ((sq (sq (sq x))) ◇ (sq ((sq (sq (sq x))) ◇ y))) = (sq (sq (sq x))) := by intro x y; exact superpose p107 p126
  have p128 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq x))) ◇ (sq (sq x))) ◇ y) ◇ ((sq (sq (sq x))) ◇ y))) = (sq (sq (sq (sq x)))) := by intro x y; exact superpose p107 p31
  have p129 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq x))) ◇ (sq (sq x))) ◇ y) ◇ ((sq (sq (sq x))) ◇ y))) = (sq (sq (sq x))) := by intro x y; exact superpose p107 p128
  have p130 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq (sq y)))) ◇ ((((sq (sq (sq y))) ◇ (sq (sq y))) ◇ z) ◇ ((sq (sq (sq (sq y)))) ◇ z))))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p107 p37
  have p131 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq y))) ◇ ((((sq (sq (sq y))) ◇ (sq (sq y))) ◇ z) ◇ ((sq (sq (sq (sq y)))) ◇ z))))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p107 p130
  have p132 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq y))) ◇ ((((sq (sq (sq y))) ◇ (sq (sq y))) ◇ z) ◇ ((sq (sq (sq y))) ◇ z))))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p107 p131
  have p133 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq y))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p129 p132
  have p134 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq (sq y))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p3 p133
  have p135 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p107 p134
  have p136 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))) = (sq (sq (sq y))) := by intro x y; exact superpose p107 p135
  have p137 : ∀ (x y : G), ((sq (sq (sq (sq x)))) ◇ ((((sq (sq (sq (sq (sq x))))) ◇ (sq (sq (sq (sq x))))) ◇ (sq ((sq (sq (sq (sq x)))) ◇ y))) ◇ (sq (sq ((sq (sq (sq (sq x)))) ◇ y))))) = (sq ((sq (sq (sq (sq x)))) ◇ y)) := by intro x y; exact superpose p107 p55
  have p138 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq (sq (sq x))))) ◇ (sq (sq (sq (sq x))))) ◇ (sq ((sq (sq (sq (sq x)))) ◇ y))) ◇ (sq (sq ((sq (sq (sq (sq x)))) ◇ y))))) = (sq ((sq (sq (sq (sq x)))) ◇ y)) := by intro x y; exact superpose p107 p137
  have p139 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq (sq x)))) ◇ (sq (sq (sq (sq x))))) ◇ (sq ((sq (sq (sq (sq x)))) ◇ y))) ◇ (sq (sq ((sq (sq (sq (sq x)))) ◇ y))))) = (sq ((sq (sq (sq (sq x)))) ◇ y)) := by intro x y; exact superpose p107 p138
  have p140 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq x))) ◇ (sq (sq (sq (sq x))))) ◇ (sq ((sq (sq (sq (sq x)))) ◇ y))) ◇ (sq (sq ((sq (sq (sq (sq x)))) ◇ y))))) = (sq ((sq (sq (sq (sq x)))) ◇ y)) := by intro x y; exact superpose p107 p139
  have p141 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((((sq (sq (sq x))) ◇ (sq (sq (sq x)))) ◇ (sq ((sq (sq (sq (sq x)))) ◇ y))) ◇ (sq (sq ((sq (sq (sq (sq x)))) ◇ y))))) = (sq ((sq (sq (sq (sq x)))) ◇ y)) := by intro x y; exact superpose p107 p140
  have p142 : ∀ (x y : G), ((sq (sq (sq x))) ◇ (((sq (sq (sq (sq x)))) ◇ (sq ((sq (sq (sq (sq x)))) ◇ y))) ◇ (sq (sq ((sq (sq (sq (sq x)))) ◇ y))))) = (sq ((sq (sq (sq (sq x)))) ◇ y)) := by intro x y; exact superpose p3 p141
  have p143 : ∀ (x y : G), ((sq (sq (sq x))) ◇ (((sq (sq (sq x))) ◇ (sq ((sq (sq (sq (sq x)))) ◇ y))) ◇ (sq (sq ((sq (sq (sq (sq x)))) ◇ y))))) = (sq ((sq (sq (sq (sq x)))) ◇ y)) := by intro x y; exact superpose p107 p142
  have p144 : ∀ (x y : G), ((sq (sq (sq x))) ◇ (((sq (sq (sq x))) ◇ (sq ((sq (sq (sq x))) ◇ y))) ◇ (sq (sq ((sq (sq (sq (sq x)))) ◇ y))))) = (sq ((sq (sq (sq (sq x)))) ◇ y)) := by intro x y; exact superpose p107 p143
  have p145 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((sq (sq (sq x))) ◇ (sq (sq ((sq (sq (sq (sq x)))) ◇ y))))) = (sq ((sq (sq (sq (sq x)))) ◇ y)) := by intro x y; exact superpose p127 p144
  have p146 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((sq (sq (sq x))) ◇ (sq (sq ((sq (sq (sq x))) ◇ y))))) = (sq ((sq (sq (sq (sq x)))) ◇ y)) := by intro x y; exact superpose p107 p145
  have p147 : ∀ (x y : G), ((sq (sq (sq x))) ◇ ((sq (sq (sq x))) ◇ (sq (sq ((sq (sq (sq x))) ◇ y))))) = (sq ((sq (sq (sq x))) ◇ y)) := by intro x y; exact superpose p107 p146
  have p148 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq y))) ◇ ((((sq (sq y)) ◇ (sq y)) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y))))))) = (sq (sq (sq y))) := by intro x y; exact superpose p107 p39
  have p149 : ∀ (x y z u : G), (((sq x) ◇ (sq (sq y))) ◇ ((sq ((sq (sq y)) ◇ z)) ◇ ((sq (sq (sq y))) ◇ ((((sq (sq (sq y))) ◇ (sq (sq y))) ◇ u) ◇ ((sq ((sq (sq y)) ◇ z)) ◇ u))))) = (sq (sq (sq (sq y)))) := by intro x y z u; exact superpose p107 p44
  have p150 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ ((sq ((sq (sq y)) ◇ z)) ◇ (sq ((sq (sq y)) ◇ z)))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p40 p149
  have p151 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq ((sq (sq y)) ◇ z)))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p3 p150
  have p152 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq ((sq (sq y)) ◇ z)))) = (sq (sq (sq y))) := by intro x y z; exact superpose p107 p151
  have p153 : ∀ (x y : G), (((sq x) ◇ ((sq ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y))))) ◇ (((sq (sq (sq y))) ◇ (sq (sq y))) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq (sq y))))))) = (sq (sq (sq y))) := by intro x y; exact superpose p107 p62
  have p154 : ∀ (x y : G), (((sq x) ◇ ((sq ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y))))) ◇ (((sq (sq (sq y))) ◇ (sq (sq y))) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq y)))))) = (sq (sq (sq y))) := by intro x y; exact superpose p107 p153
  have p155 : ∀ (x y : G), (((sq x) ◇ ((sq ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y))))) ◇ (((sq (sq (sq y))) ◇ (sq (sq y))) ◇ (sq (sq (sq (sq y)))))) = (sq (sq (sq y))) := by intro x y; exact superpose p3 p154
  have p156 : ∀ (x y : G), (((sq x) ◇ ((sq ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y))))) ◇ (((sq (sq (sq y))) ◇ (sq (sq y))) ◇ (sq (sq (sq y))))) = (sq (sq (sq y))) := by intro x y; exact superpose p107 p155
  have p157 : ∀ (x y : G), (((sq x) ◇ ((sq ((sq (sq (sq y))) ◇ (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y))))) ◇ (sq (sq (sq y)))) = (sq (sq (sq y))) := by intro x y; exact superpose p136 p156
  have p158 : ∀ (x : G), ((sq (sq (sq x))) ◇ (sq (sq x))) = (sq (sq (sq x))) := by intro x; exact superpose p113 p157
  have p159 : ∀ (x y : G), (((sq x) ◇ ((sq ((sq (sq y)) ◇ (sq y))) ◇ ((sq (sq y)) ◇ (sq y)))) ◇ (((sq (sq y)) ◇ (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq (sq y)))))) = (sq (sq y)) := by intro x y; exact superpose p107 p62
  have p160 : ∀ (x y z : G), (((sq x) ◇ (sq (sq (sq y)))) ◇ (sq (sq ((((sq (sq (sq y))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ z)))) = (sq (sq y)) := by intro x y z; exact superpose p158 p109
  have p161 : ∀ (x y z : G), (((sq x) ◇ (sq (sq (sq y)))) ◇ (sq (sq (((sq (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ z)))) = (sq (sq y)) := by intro x y z; exact superpose p158 p160
  have p162 : ∀ (x y z : G), (((sq x) ◇ (sq (sq (sq y)))) ◇ (sq (sq ((sq (sq (sq (sq y)))) ◇ z)))) = (sq (sq y)) := by intro x y z; exact superpose p3 p161
  have p163 : ∀ (x y z : G), (((sq x) ◇ (sq (sq (sq y)))) ◇ (sq (sq ((sq (sq (sq y))) ◇ z)))) = (sq (sq y)) := by intro x y z; exact superpose p107 p162
  have p164 : ∀ (y : G), (sq (sq (sq (sq y)))) = (sq (sq y)) := by intro y; exact superpose p152 p163
  have p165 : ∀ (x : G), (sq (sq (sq x))) = (sq (sq x)) := by intro x; exact superpose p107 p164
  have p166 : ∀ (x y : G), (((sq x) ◇ ((sq (sq y)) ◇ (sq (sq y)))) ◇ (sq (sq (sq (((sq (sq (sq y))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))))))) = (sq (sq y)) := by intro x y; exact superpose p165 p108
  have p167 : ∀ (x y : G), (((sq x) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq (((sq (sq (sq y))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))))))) = (sq (sq y)) := by intro x y; exact superpose p3 p166
  have p168 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq (((sq (sq (sq y))) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))))))) = (sq (sq y)) := by intro x y; exact superpose p165 p167
  have p169 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq (((sq (sq y)) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))))))) = (sq (sq y)) := by intro x y; exact superpose p165 p168
  have p170 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq ((sq (sq (sq y))) ◇ (sq (sq (sq y)))))))) = (sq (sq y)) := by intro x y; exact superpose p3 p169
  have p171 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq ((sq (sq y)) ◇ (sq (sq (sq y)))))))) = (sq (sq y)) := by intro x y; exact superpose p165 p170
  have p172 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq ((sq (sq y)) ◇ (sq (sq y))))))) = (sq (sq y)) := by intro x y; exact superpose p165 p171
  have p173 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq (sq (sq (sq y))))))) = (sq (sq y)) := by intro x y; exact superpose p3 p172
  have p174 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq (sq (sq y)))))) = (sq (sq y)) := by intro x y; exact superpose p165 p173
  have p175 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq (sq y))))) = (sq (sq y)) := by intro x y; exact superpose p165 p174
  have p176 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))) = (sq (sq y)) := by intro x y; exact superpose p165 p175
  have p177 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq y))) = (sq (sq y)) := by intro x y; exact superpose p165 p176
  have p178 : ∀ (x y : G), ((sq (sq x)) ◇ ((((sq (sq (sq x))) ◇ (sq (sq x))) ◇ (sq (sq ((sq x) ◇ y)))) ◇ (sq (sq (sq ((sq x) ◇ y)))))) = (sq (sq ((sq x) ◇ y))) := by intro x y; exact superpose p165 p61
  have p179 : ∀ (x y : G), ((sq (sq x)) ◇ ((((sq (sq x)) ◇ (sq (sq x))) ◇ (sq (sq ((sq x) ◇ y)))) ◇ (sq (sq (sq ((sq x) ◇ y)))))) = (sq (sq ((sq x) ◇ y))) := by intro x y; exact superpose p165 p178
  have p180 : ∀ (x y : G), ((sq (sq x)) ◇ (((sq (sq (sq x))) ◇ (sq (sq ((sq x) ◇ y)))) ◇ (sq (sq (sq ((sq x) ◇ y)))))) = (sq (sq ((sq x) ◇ y))) := by intro x y; exact superpose p3 p179
  have p181 : ∀ (x y : G), ((sq (sq x)) ◇ (((sq (sq x)) ◇ (sq (sq ((sq x) ◇ y)))) ◇ (sq (sq (sq ((sq x) ◇ y)))))) = (sq (sq ((sq x) ◇ y))) := by intro x y; exact superpose p165 p180
  have p182 : ∀ (x y : G), ((sq (sq x)) ◇ (((sq (sq x)) ◇ (sq (sq ((sq x) ◇ y)))) ◇ (sq (sq ((sq x) ◇ y))))) = (sq (sq ((sq x) ◇ y))) := by intro x y; exact superpose p165 p181
  have p183 : ∀ (x y : G), ((sq (sq x)) ◇ (sq (sq ((sq x) ◇ y)))) = (sq (sq ((sq x) ◇ y))) := by intro x y; exact superpose p177 p182
  have p184 : ∀ (x y z : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ (((sq (sq y)) ◇ (y ◇ ((sq (sq y)) ◇ (sq (sq y))))) ◇ (sq (sq (sq y))))) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z; exact superpose p165 p56
  have p185 : ∀ (x y z : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ (((sq (sq y)) ◇ (y ◇ (sq (sq (sq y))))) ◇ (sq (sq (sq y))))) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z; exact superpose p3 p184
  have p186 : ∀ (x y z : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ (((sq (sq y)) ◇ (y ◇ (sq (sq y)))) ◇ (sq (sq (sq y))))) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z; exact superpose p165 p185
  have p187 : ∀ (x y z : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ (((sq (sq y)) ◇ (y ◇ (sq (sq y)))) ◇ (sq (sq y)))) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z; exact superpose p165 p186
  have p188 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ ((((sq (sq y)) ◇ (sq (sq y))) ◇ (sq (sq ((sq y) ◇ z)))) ◇ (sq (sq (sq ((sq y) ◇ z)))))) = (sq (sq ((sq y) ◇ z))) := by intro x y z; exact superpose p165 p51
  have p189 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ (((sq (sq (sq y))) ◇ (sq (sq ((sq y) ◇ z)))) ◇ (sq (sq (sq ((sq y) ◇ z)))))) = (sq (sq ((sq y) ◇ z))) := by intro x y z; exact superpose p3 p188
  have p190 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ (((sq (sq y)) ◇ (sq (sq ((sq y) ◇ z)))) ◇ (sq (sq (sq ((sq y) ◇ z)))))) = (sq (sq ((sq y) ◇ z))) := by intro x y z; exact superpose p165 p189
  have p191 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ ((sq (sq ((sq y) ◇ z))) ◇ (sq (sq (sq ((sq y) ◇ z)))))) = (sq (sq ((sq y) ◇ z))) := by intro x y z; exact superpose p183 p190
  have p192 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ ((sq (sq ((sq y) ◇ z))) ◇ (sq (sq ((sq y) ◇ z))))) = (sq (sq ((sq y) ◇ z))) := by intro x y z; exact superpose p165 p191
  have p193 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq ((sq y) ◇ z))))) = (sq (sq ((sq y) ◇ z))) := by intro x y z; exact superpose p3 p192
  have p194 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq ((sq y) ◇ z)))) = (sq (sq ((sq y) ◇ z))) := by intro x y z; exact superpose p165 p193
  have p195 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq y)) ◇ (sq (sq y)))) ◇ (sq (sq ((sq y) ◇ z)))) = (sq (sq y)) := by intro x y z; exact superpose p165 p49
  have p196 : ∀ (x y z : G), (((sq x) ◇ (sq (sq (sq y)))) ◇ (sq (sq ((sq y) ◇ z)))) = (sq (sq y)) := by intro x y z; exact superpose p3 p195
  have p197 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq ((sq y) ◇ z)))) = (sq (sq y)) := by intro x y z; exact superpose p165 p196
  have p198 : ∀ (x y : G), (sq (sq ((sq x) ◇ y))) = (sq (sq x)) := by intro x y; exact superpose p194 p197
  have p199 : ∀ (x y : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ (y ◇ ((sq (sq y)) ◇ (sq (sq y))))) = (sq (sq (sq y))) := by intro x y; exact superpose p165 p46
  have p200 : ∀ (x y : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ (y ◇ (sq (sq (sq y))))) = (sq (sq (sq y))) := by intro x y; exact superpose p3 p199
  have p201 : ∀ (x y : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ (y ◇ (sq (sq y)))) = (sq (sq (sq y))) := by intro x y; exact superpose p165 p200
  have p202 : ∀ (x y : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ (y ◇ (sq (sq y)))) = (sq (sq y)) := by intro x y; exact superpose p165 p201
  have p203 : ∀ (x y : G), (((sq x) ◇ ((sq ((sq (sq y)) ◇ (sq y))) ◇ ((sq (sq y)) ◇ (sq y)))) ◇ (((sq (sq y)) ◇ (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq y))))) = (sq (sq y)) := by intro x y; exact superpose p165 p159
  have p204 : ∀ (x y : G), (((sq x) ◇ ((sq ((sq (sq y)) ◇ (sq y))) ◇ ((sq (sq y)) ◇ (sq y)))) ◇ (((sq (sq y)) ◇ (sq y)) ◇ (sq (sq (sq y))))) = (sq (sq y)) := by intro x y; exact superpose p3 p203
  have p205 : ∀ (x y : G), (((sq x) ◇ ((sq ((sq (sq y)) ◇ (sq y))) ◇ ((sq (sq y)) ◇ (sq y)))) ◇ (((sq (sq y)) ◇ (sq y)) ◇ (sq (sq y)))) = (sq (sq y)) := by intro x y; exact superpose p165 p204
  have p206 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq (sq y)) ◇ ((sq (sq (sq y))) ◇ ((((sq (sq y)) ◇ (sq y)) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y))))))) = (sq (sq (sq y))) := by intro x y; exact superpose p165 p148
  have p207 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ ((((sq (sq y)) ◇ (sq y)) ◇ (sq (sq (sq y)))) ◇ (sq (sq (sq y))))))) = (sq (sq (sq y))) := by intro x y; exact superpose p165 p206
  have p208 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ ((((sq (sq y)) ◇ (sq y)) ◇ (sq (sq y))) ◇ (sq (sq (sq y))))))) = (sq (sq (sq y))) := by intro x y; exact superpose p165 p207
  have p209 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ ((((sq (sq y)) ◇ (sq y)) ◇ (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq (sq y))) := by intro x y; exact superpose p165 p208
  have p210 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ ((((sq (sq y)) ◇ (sq y)) ◇ (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq y)) := by intro x y; exact superpose p165 p209
  have p211 : ∀ (x y : G), ((sq (sq x)) ◇ ((sq (sq (sq x))) ◇ (sq (sq ((sq (sq (sq x))) ◇ y))))) = (sq ((sq (sq (sq x))) ◇ y)) := by intro x y; exact superpose p165 p147
  have p212 : ∀ (x y : G), ((sq (sq x)) ◇ ((sq (sq x)) ◇ (sq (sq ((sq (sq (sq x))) ◇ y))))) = (sq ((sq (sq (sq x))) ◇ y)) := by intro x y; exact superpose p165 p211
  have p213 : ∀ (x y : G), ((sq (sq x)) ◇ ((sq (sq x)) ◇ (sq (sq ((sq (sq x)) ◇ y))))) = (sq ((sq (sq (sq x))) ◇ y)) := by intro x y; exact superpose p165 p212
  have p214 : ∀ (x y : G), ((sq (sq x)) ◇ ((sq (sq x)) ◇ (sq (sq (sq x))))) = (sq ((sq (sq (sq x))) ◇ y)) := by intro x y; exact superpose p198 p213
  have p215 : ∀ (x y : G), ((sq (sq x)) ◇ ((sq (sq x)) ◇ (sq (sq x)))) = (sq ((sq (sq (sq x))) ◇ y)) := by intro x y; exact superpose p165 p214
  have p216 : ∀ (x y : G), ((sq (sq x)) ◇ (sq (sq (sq x)))) = (sq ((sq (sq (sq x))) ◇ y)) := by intro x y; exact superpose p3 p215
  have p217 : ∀ (x y : G), ((sq (sq x)) ◇ (sq (sq x))) = (sq ((sq (sq (sq x))) ◇ y)) := by intro x y; exact superpose p165 p216
  have p218 : ∀ (x y : G), (sq (sq (sq x))) = (sq ((sq (sq (sq x))) ◇ y)) := by intro x y; exact superpose p3 p217
  have p219 : ∀ (x y : G), (sq (sq x)) = (sq ((sq (sq (sq x))) ◇ y)) := by intro x y; exact superpose p165 p218
  have p220 : ∀ (x y : G), (sq (sq x)) = (sq ((sq (sq x)) ◇ y)) := by intro x y; exact superpose p165 p219
  have p221 : ∀ (x y : G), (sq ((sq (sq x)) ◇ y)) = (sq (sq x)) := by intro x y; symm; apply p220
  have p222 : ∀ (x : G), ((sq (sq x)) ◇ ((((sq (sq x)) ◇ (sq x)) ◇ (sq (sq x))) ◇ (sq (sq (sq x))))) = (sq (sq (sq x))) := by intro x; exact superpose p165 p111
  have p223 : ∀ (x : G), ((sq (sq x)) ◇ ((((sq (sq x)) ◇ (sq x)) ◇ (sq (sq x))) ◇ (sq (sq x)))) = (sq (sq (sq x))) := by intro x; exact superpose p165 p222
  have p224 : ∀ (x : G), ((sq (sq x)) ◇ ((((sq (sq x)) ◇ (sq x)) ◇ (sq (sq x))) ◇ (sq (sq x)))) = (sq (sq x)) := by intro x; exact superpose p165 p223
  have p225 : ∀ (x y z : G), (((sq x) ◇ ((((sq y) ◇ (sq z)) ◇ (sq (sq z))) ◇ ((sq y) ◇ (sq z)))) ◇ (sq (sq z))) = ((sq y) ◇ (sq z)) := by intro x y z; exact superpose p165 p110
  have p226 : ∀ (x y z u w : G), (((sq x) ◇ ((y ◇ ((sq z) ◇ (u ◇ ((sq w) ◇ ((sq u) ◇ u))))) ◇ y)) ◇ (((sq w) ◇ ((sq u) ◇ u)) ◇ (y ◇ ((sq (sq u)) ◇ u)))) = y := by intro x y z u w; exact superpose p165 p57
  have p227 : ∀ (x y : G), (((sq x) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ (sq y)))) ◇ (((sq (sq y)) ◇ (sq y)) ◇ (sq (sq y)))) = (sq (sq y)) := by intro x y; exact superpose p221 p205
  have p228 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq y)))) = (sq (sq y)) := by intro x y; exact superpose p224 p210
  have p229 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ (sq (sq (sq y)))) = (sq (sq y)) := by intro x y; exact superpose p3 p228
  have p230 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ (sq (sq y))) = (sq (sq y)) := by intro x y; exact superpose p165 p229
  have p231 : ∀ (x y : G), (((sq x) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ (sq y)))) ◇ (sq (sq y))) = (sq (sq y)) := by intro x y; exact superpose p230 p227
  have p232 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq y)) ◇ ((sq z) ◇ (sq y)))) ◇ (sq (sq y))) = ((sq z) ◇ (sq y)) := by intro x y z; exact superpose p230 p225
  have p233 : ∀ (x : G), ((sq (sq x)) ◇ (sq x)) = (sq (sq x)) := by intro x; exact superpose p232 p231
  have p234 : ∀ (x y : G), (((sq x) ◇ ((sq (sq y)) ◇ (sq y))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p165 p16
  have p235 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p233 p234
  have p236 : ∀ (x : G), (sq (sq x)) = (sq x) := by intro x; exact superpose p177 p235
  have p237 : ∀ (x y z : G), (((sq (sq x)) ◇ y) ◇ ((((sq y) ◇ y) ◇ z) ◇ ((sq (sq y)) ◇ z))) = (sq (sq y)) := by intro x y z; exact superpose p165 p22
  have p238 : ∀ (x y z : G), (((sq x) ◇ y) ◇ ((((sq y) ◇ y) ◇ z) ◇ ((sq (sq y)) ◇ z))) = (sq (sq y)) := by intro x y z; exact superpose p236 p237
  have p239 : ∀ (x y z : G), (((sq x) ◇ y) ◇ ((((sq y) ◇ y) ◇ z) ◇ ((sq y) ◇ z))) = (sq (sq y)) := by intro x y z; exact superpose p236 p238
  have p240 : ∀ (x y z : G), (((sq x) ◇ y) ◇ ((((sq y) ◇ y) ◇ z) ◇ ((sq y) ◇ z))) = (sq y) := by intro x y z; exact superpose p236 p239
  have p241 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ ((((sq (sq y)) ◇ (sq (sq y))) ◇ z) ◇ ((sq (sq (sq (sq y)))) ◇ z))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p165 p22
  have p242 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ ((((sq (sq y)) ◇ (sq (sq y))) ◇ z) ◇ ((sq (sq (sq (sq y)))) ◇ z))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p236 p241
  have p243 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ ((((sq y) ◇ (sq (sq y))) ◇ z) ◇ ((sq (sq (sq (sq y)))) ◇ z))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p236 p242
  have p244 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ ((((sq y) ◇ (sq y)) ◇ z) ◇ ((sq (sq (sq (sq y)))) ◇ z))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p236 p243
  have p245 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (((sq (sq y)) ◇ z) ◇ ((sq (sq (sq (sq y)))) ◇ z))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p3 p244
  have p246 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (((sq y) ◇ z) ◇ ((sq (sq (sq (sq y)))) ◇ z))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p236 p245
  have p247 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (((sq y) ◇ z) ◇ ((sq (sq (sq y))) ◇ z))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p236 p246
  have p248 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (((sq y) ◇ z) ◇ ((sq (sq y)) ◇ z))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p236 p247
  have p249 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (((sq y) ◇ z) ◇ ((sq y) ◇ z))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p236 p248
  have p250 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (sq ((sq y) ◇ z))) = (sq (sq (sq (sq y)))) := by intro x y z; exact superpose p3 p249
  have p251 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (sq ((sq y) ◇ z))) = (sq (sq (sq y))) := by intro x y z; exact superpose p236 p250
  have p252 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (sq ((sq y) ◇ z))) = (sq (sq y)) := by intro x y z; exact superpose p236 p251
  have p253 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (sq ((sq y) ◇ z))) = (sq y) := by intro x y z; exact superpose p236 p252
  have p254 : ∀ (x y : G), (((sq x) ◇ (sq (sq y))) ◇ ((sq ((sq (sq y)) ◇ (sq (sq y)))) ◇ ((sq (sq (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p165 p28
  have p255 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq ((sq (sq y)) ◇ (sq (sq y)))) ◇ ((sq (sq (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p254
  have p256 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq ((sq y) ◇ (sq (sq y)))) ◇ ((sq (sq (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p255
  have p257 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq ((sq y) ◇ (sq y))) ◇ ((sq (sq (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p256
  have p258 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p3 p257
  have p259 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq (sq y)) ◇ ((sq (sq (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p258
  have p260 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq (sq (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p259
  have p261 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq (sq (sq y))) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p260
  have p262 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq (sq y)) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p261
  have p263 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p262
  have p264 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ ((sq (sq y)) ◇ (sq (sq y)))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p263
  have p265 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ ((sq y) ◇ (sq (sq y)))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p264
  have p266 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ ((sq y) ◇ (sq y))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p265
  have p267 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ (sq (sq y))))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p3 p266
  have p268 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ (sq y)))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p267
  have p269 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq y) ◇ (sq (sq y)))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p3 p268
  have p270 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ ((sq y) ◇ (sq y))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p269
  have p271 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ (sq (sq y))) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p3 p270
  have p272 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ (sq y)) = (sq (sq (sq (sq y)))) := by intro x y; exact superpose p236 p271
  have p273 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ (sq y)) = (sq (sq (sq y))) := by intro x y; exact superpose p236 p272
  have p274 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ (sq y)) = (sq (sq y)) := by intro x y; exact superpose p236 p273
  have p275 : ∀ (x y : G), (((sq x) ◇ (sq y)) ◇ (sq y)) = (sq y) := by intro x y; exact superpose p236 p274
  have p276 : ∀ (x y z : G), (((sq x) ◇ (sq (sq y))) ◇ ((((sq (sq y)) ◇ (sq (sq y))) ◇ (sq ((sq (sq y)) ◇ z))) ◇ (sq (sq ((sq (sq y)) ◇ z))))) = (sq ((sq (sq y)) ◇ z)) := by intro x y z; exact superpose p165 p29
  have p277 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ ((((sq (sq y)) ◇ (sq (sq y))) ◇ (sq ((sq (sq y)) ◇ z))) ◇ (sq (sq ((sq (sq y)) ◇ z))))) = (sq ((sq (sq y)) ◇ z)) := by intro x y z; exact superpose p236 p276
  have p278 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ ((((sq y) ◇ (sq (sq y))) ◇ (sq ((sq (sq y)) ◇ z))) ◇ (sq (sq ((sq (sq y)) ◇ z))))) = (sq ((sq (sq y)) ◇ z)) := by intro x y z; exact superpose p236 p277
  have p279 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ ((((sq y) ◇ (sq y)) ◇ (sq ((sq (sq y)) ◇ z))) ◇ (sq (sq ((sq (sq y)) ◇ z))))) = (sq ((sq (sq y)) ◇ z)) := by intro x y z; exact superpose p236 p278
  have p280 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (((sq (sq y)) ◇ (sq ((sq (sq y)) ◇ z))) ◇ (sq (sq ((sq (sq y)) ◇ z))))) = (sq ((sq (sq y)) ◇ z)) := by intro x y z; exact superpose p3 p279
  have p281 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (((sq y) ◇ (sq ((sq (sq y)) ◇ z))) ◇ (sq (sq ((sq (sq y)) ◇ z))))) = (sq ((sq (sq y)) ◇ z)) := by intro x y z; exact superpose p236 p280
  have p282 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (((sq y) ◇ (sq ((sq y) ◇ z))) ◇ (sq (sq ((sq (sq y)) ◇ z))))) = (sq ((sq (sq y)) ◇ z)) := by intro x y z; exact superpose p236 p281
  have p283 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (((sq y) ◇ (sq ((sq y) ◇ z))) ◇ (sq (sq ((sq y) ◇ z))))) = (sq ((sq (sq y)) ◇ z)) := by intro x y z; exact superpose p236 p282
  have p284 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (((sq y) ◇ (sq ((sq y) ◇ z))) ◇ (sq ((sq y) ◇ z)))) = (sq ((sq (sq y)) ◇ z)) := by intro x y z; exact superpose p236 p283
  have p285 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ (sq ((sq y) ◇ z))) = (sq ((sq (sq y)) ◇ z)) := by intro x y z; exact superpose p275 p284
  have p286 : ∀ (y z : G), (sq y) = (sq ((sq (sq y)) ◇ z)) := by intro y z; exact superpose p253 p285
  have p287 : ∀ (y z : G), (sq y) = (sq ((sq y) ◇ z)) := by intro y z; exact superpose p236 p286
  have p288 : ∀ (x y : G), (sq ((sq x) ◇ y)) = (sq x) := by intro x y; symm; apply p287
  have p289 : ∀ (x y z u : G), (((sq x) ◇ ((sq (sq y)) ◇ ((sq z) ◇ ((sq (sq y)) ◇ (sq (sq y)))))) ◇ ((sq (sq ((sq (sq y)) ◇ u))) ◇ (sq (sq y)))) = ((sq z) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) := by intro x y z u; exact superpose p165 p25
  have p290 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ ((sq (sq y)) ◇ (sq (sq y)))))) ◇ ((sq (sq ((sq (sq y)) ◇ u))) ◇ (sq (sq y)))) = ((sq z) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) := by intro x y z u; exact superpose p236 p289
  have p291 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ ((sq y) ◇ (sq (sq y)))))) ◇ ((sq (sq ((sq (sq y)) ◇ u))) ◇ (sq (sq y)))) = ((sq z) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) := by intro x y z u; exact superpose p236 p290
  have p292 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ ((sq y) ◇ (sq y))))) ◇ ((sq (sq ((sq (sq y)) ◇ u))) ◇ (sq (sq y)))) = ((sq z) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) := by intro x y z u; exact superpose p236 p291
  have p293 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq (sq y))))) ◇ ((sq (sq ((sq (sq y)) ◇ u))) ◇ (sq (sq y)))) = ((sq z) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) := by intro x y z u; exact superpose p3 p292
  have p294 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ ((sq (sq ((sq (sq y)) ◇ u))) ◇ (sq (sq y)))) = ((sq z) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) := by intro x y z u; exact superpose p236 p293
  have p295 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ ((sq (sq ((sq y) ◇ u))) ◇ (sq (sq y)))) = ((sq z) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) := by intro x y z u; exact superpose p236 p294
  have p296 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ ((sq (sq y)) ◇ (sq (sq y)))) = ((sq z) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) := by intro x y z; exact superpose p288 p295
  have p297 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ ((sq y) ◇ (sq (sq y)))) = ((sq z) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) := by intro x y z; exact superpose p236 p296
  have p298 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ ((sq y) ◇ (sq y))) = ((sq z) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) := by intro x y z; exact superpose p236 p297
  have p299 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (sq (sq y))) = ((sq z) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) := by intro x y z; exact superpose p3 p298
  have p300 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (sq y)) = ((sq z) ◇ ((sq (sq (sq y))) ◇ (sq (sq y)))) := by intro x y z; exact superpose p236 p299
  have p301 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (sq y)) = ((sq z) ◇ ((sq (sq y)) ◇ (sq (sq y)))) := by intro x y z; exact superpose p236 p300
  have p302 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (sq y)) = ((sq z) ◇ ((sq y) ◇ (sq (sq y)))) := by intro x y z; exact superpose p236 p301
  have p303 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (sq y)) = ((sq z) ◇ ((sq y) ◇ (sq y))) := by intro x y z; exact superpose p236 p302
  have p304 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (sq y)) = ((sq z) ◇ (sq (sq y))) := by intro x y z; exact superpose p3 p303
  have p305 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (sq y)) = ((sq z) ◇ (sq y)) := by intro x y z; exact superpose p236 p304
  have p306 : ∀ (x y z u w : G), (((sq x) ◇ ((y ◇ ((sq z) ◇ (u ◇ ((sq w) ◇ ((sq u) ◇ u))))) ◇ y)) ◇ (((sq w) ◇ ((sq u) ◇ u)) ◇ (y ◇ ((sq u) ◇ u)))) = y := by intro x y z u w; exact superpose p236 p226
  have p307 : ∀ (x y : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ (y ◇ (sq y))) = (sq (sq y)) := by intro x y; exact superpose p236 p202
  have p308 : ∀ (x y : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ (y ◇ (sq y))) = (sq y) := by intro x y; exact superpose p236 p307
  have p309 : ∀ (x y z : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ (((sq y) ◇ (y ◇ (sq (sq y)))) ◇ (sq (sq y)))) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z; exact superpose p236 p187
  have p310 : ∀ (x y z : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ (((sq y) ◇ (y ◇ (sq y))) ◇ (sq (sq y)))) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z; exact superpose p236 p309
  have p311 : ∀ (x y z : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ (((sq y) ◇ (y ◇ (sq y))) ◇ (sq y))) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z; exact superpose p236 p310
  have p312 : ∀ (x y z u : G), (((sq x) ◇ ((sq ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z))))) ◇ ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))))) ◇ (sq ((sq u) ◇ (sq z)))) = ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))) := by intro x y z u; exact superpose p305 p11
  have p313 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))))) ◇ (sq ((sq u) ◇ (sq z)))) = ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))) := by intro x y z u; exact superpose p288 p312
  have p314 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))))) ◇ (sq u)) = ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))) := by intro x y z u; exact superpose p288 p313
  have p315 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (((sq z) ◇ (sq y)) ◇ ((sq ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (sq y)))) = (sq ((sq y) ◇ ((sq z) ◇ (sq y)))) := by intro x y z; exact superpose p305 p240
  have p316 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (((sq z) ◇ (sq y)) ◇ ((sq y) ◇ (sq y)))) = (sq ((sq y) ◇ ((sq z) ◇ (sq y)))) := by intro x y z; exact superpose p288 p315
  have p317 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (((sq z) ◇ (sq y)) ◇ (sq (sq y)))) = (sq ((sq y) ◇ ((sq z) ◇ (sq y)))) := by intro x y z; exact superpose p3 p316
  have p318 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (((sq z) ◇ (sq y)) ◇ (sq y))) = (sq ((sq y) ◇ ((sq z) ◇ (sq y)))) := by intro x y z; exact superpose p236 p317
  have p319 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) ◇ (sq y)) = (sq ((sq y) ◇ ((sq z) ◇ (sq y)))) := by intro x y z; exact superpose p275 p318
  have p320 : ∀ (z y : G), ((sq z) ◇ (sq y)) = (sq ((sq y) ◇ ((sq z) ◇ (sq y)))) := by intro z y; exact superpose p305 p319
  have p321 : ∀ (x y : G), ((sq x) ◇ (sq y)) = (sq y) := by intro x y; exact superpose p288 p320
  have p322 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ ((sq y) ◇ ((sq z) ◇ (sq z))))) ◇ (sq u)) = ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))) := by intro x y z u; exact superpose p321 p314
  have p323 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ ((sq y) ◇ (sq (sq z))))) ◇ (sq u)) = ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))) := by intro x y z u; exact superpose p3 p322
  have p324 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ ((sq y) ◇ (sq z)))) ◇ (sq u)) = ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))) := by intro x y z u; exact superpose p236 p323
  have p325 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ (sq z))) ◇ (sq u)) = ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))) := by intro x y z u; exact superpose p321 p324
  have p326 : ∀ (x z u y : G), (((sq x) ◇ (sq z)) ◇ (sq u)) = ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))) := by intro x z u y; exact superpose p321 p325
  have p327 : ∀ (z u y : G), ((sq z) ◇ (sq u)) = ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))) := by intro z u y; exact superpose p321 p326
  have p328 : ∀ (u y z : G), (sq u) = ((sq y) ◇ ((sq z) ◇ ((sq u) ◇ (sq z)))) := by intro u y z; exact superpose p321 p327
  have p329 : ∀ (u y z : G), (sq u) = ((sq y) ◇ ((sq z) ◇ (sq z))) := by intro u y z; exact superpose p321 p328
  have p330 : ∀ (u y z : G), (sq u) = ((sq y) ◇ (sq (sq z))) := by intro u y z; exact superpose p3 p329
  have p331 : ∀ (u y z : G), (sq u) = ((sq y) ◇ (sq z)) := by intro u y z; exact superpose p236 p330
  have p332 : ∀ (x y : G), (sq x) = (sq y) := by intro x y; exact superpose p321 p331
  have p333 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ (sq z)) = y := by intro x y z; exact superpose p332 p11
  have p334 : ∀ (x y z u : G), (((sq x) ◇ ((y ◇ z) ◇ y)) ◇ ((sq u) ◇ (y ◇ z))) = y := by intro x y z u; exact superpose p332 p12
  have p335 : ∀ (x y z u w v5 v6 : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ u))) ◇ ((((((sq u) ◇ u) ◇ w) ◇ ((sq (u ◇ v5)) ◇ w)) ◇ v6) ◇ (((sq z) ◇ u) ◇ v6))) = ((sq z) ◇ u) := by intro x y z u w v5 v6; exact superpose p332 p41
  have p336 : ∀ (x y z u w v5 v6 : G), (((sq x) ◇ ((sq (y ◇ z)) ◇ ((sq u) ◇ y))) ◇ ((((((sq y) ◇ y) ◇ w) ◇ ((sq (y ◇ z)) ◇ w)) ◇ v5) ◇ (((sq u) ◇ y) ◇ v5))) = ((sq v6) ◇ y) := by intro x y z u w v5 v6; exact superpose p332 p41
  have p337 : ∀ (x y z : G), ((sq x) ◇ y) = ((sq z) ◇ y) := by intro x y z; exact superpose p335 p336
  have p338 : ∀ (x y z : G), (((sq x) ◇ ((sq y) ◇ z)) ◇ (z ◇ (sq z))) = (sq z) := by intro x y z; exact superpose p332 p308
  have p339 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ (sq z))) ◇ (((sq y) ◇ u) ◇ ((sq z) ◇ u))) = (sq z) := by intro x y z u; exact superpose p321 p6
  have p340 : ∀ (x z y u : G), (((sq x) ◇ (sq z)) ◇ (((sq y) ◇ u) ◇ ((sq z) ◇ u))) = (sq z) := by intro x z y u; exact superpose p321 p339
  have p341 : ∀ (x y z : G), ((sq x) ◇ (((sq y) ◇ z) ◇ ((sq x) ◇ z))) = (sq x) := by intro x y z; exact superpose p321 p340
  have p342 : ∀ (x y z u w : G), (((sq x) ◇ ((y ◇ (sq z)) ◇ y)) ◇ (((sq u) ◇ w) ◇ (y ◇ w))) = y := by intro x y z u w; exact superpose p337 p6
  have p343 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ z)) ◇ (sq u)) = z := by intro x y z u; exact superpose p332 p333
  have p344 : ∀ (x y z u w : G), (((sq x) ◇ y) ◇ ((((sq z) ◇ y) ◇ u) ◇ ((sq w) ◇ u))) = (sq w) := by intro x y z u w; exact superpose p343 p6
  have p345 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ z)) ◇ (z ◇ (sq u))) = (sq z) := by intro x y z u; exact superpose p332 p338
  have p346 : ∀ (x y z u w : G), (((sq x) ◇ (sq y)) ◇ (sq z)) = (((sq u) ◇ w) ◇ ((sq y) ◇ w)) := by intro x y z u w; exact superpose p341 p343
  have p347 : ∀ (y z u w : G), ((sq y) ◇ (sq z)) = (((sq u) ◇ w) ◇ ((sq y) ◇ w)) := by intro y z u w; exact superpose p321 p346
  have p348 : ∀ (z u w y : G), (sq z) = (((sq u) ◇ w) ◇ ((sq y) ◇ w)) := by intro z u w y; exact superpose p321 p347
  have p349 : ∀ (x y z u : G), (((sq x) ◇ y) ◇ ((sq z) ◇ y)) = (sq u) := by intro x y z u; symm; apply p348
  have p351 : ∀ (x y z u w v5 : G), (((sq x) ◇ ((sq y) ◇ z)) ◇ (z ◇ (((sq u) ◇ w) ◇ ((sq v5) ◇ w)))) = (sq z) := by intro x y z u w v5; exact superpose p349 p345
  have p353 : ∀ (x y z u w : G), (((sq x) ◇ y) ◇ ((sq z) ◇ ((sq u) ◇ ((sq w) ◇ y)))) = (sq u) := by intro x y z u w; exact superpose p343 p334
  have p354 : ∀ (x y z u w : G), (((sq x) ◇ ((sq y) ◇ z)) ◇ ((sq z) ◇ ((sq u) ◇ (z ◇ (sq w))))) = (sq u) := by intro x y z u w; exact superpose p345 p344
  have p355 : ∀ (x y z u w : G), (((sq x) ◇ ((y ◇ z) ◇ y)) ◇ (y ◇ ((sq u) ◇ ((sq w) ◇ (y ◇ z))))) = (sq u) := by intro x y z u w; exact superpose p334 p344
  have p356 : ∀ (x y z u w v5 : G), (((sq x) ◇ ((sq y) ◇ z)) ◇ ((sq u) ◇ ((sq w) ◇ (z ◇ (sq v5))))) = (sq w) := by intro x y z u w v5; exact superpose p332 p354
  have p357 : ∀ (x y z u w v5 : G), (((sq x) ◇ (((sq y) ◇ ((sq z) ◇ (u ◇ ((sq w) ◇ ((sq u) ◇ u))))) ◇ (sq y))) ◇ (sq v5)) = (sq y) := by intro x y z u w v5; exact superpose p349 p306
  have p358 : ∀ (x y z u w : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) ◇ (sq u)) = (sq w) := by intro x y z u w; exact superpose p343 p357
  have p359 : ∀ (x y z u w v5 v6 v7 : G), (((sq x) ◇ ((((sq y) ◇ ((sq z) ◇ u)) ◇ ((sq w) ◇ (((sq v5) ◇ (u ◇ (sq v6))) ◇ ((sq v7) ◇ ((sq ((sq v5) ◇ (u ◇ (sq v6)))) ◇ ((sq v5) ◇ (u ◇ (sq v6)))))))) ◇ ((sq y) ◇ ((sq z) ◇ u)))) ◇ (((sq v7) ◇ ((sq ((sq v5) ◇ (u ◇ (sq v6)))) ◇ ((sq v5) ◇ (u ◇ (sq v6))))) ◇ (sq v5))) = ((sq y) ◇ ((sq z) ◇ u)) := by intro x y z u w v5 v6 v7; exact superpose p356 p306
  have p360 : ∀ (x y z u w v5 v6 v7 : G), (((sq x) ◇ ((((sq y) ◇ ((sq z) ◇ u)) ◇ ((sq w) ◇ (sq ((sq v5) ◇ (u ◇ (sq v6)))))) ◇ ((sq y) ◇ ((sq z) ◇ u)))) ◇ (((sq v7) ◇ ((sq ((sq v5) ◇ (u ◇ (sq v6)))) ◇ ((sq v5) ◇ (u ◇ (sq v6))))) ◇ (sq v5))) = ((sq y) ◇ ((sq z) ◇ u)) := by intro x y z u w v5 v6 v7; exact superpose p353 p359
  have p361 : ∀ (x y z u v5 v6 v7 : G), (((sq x) ◇ ((((sq y) ◇ ((sq z) ◇ u)) ◇ (sq ((sq v5) ◇ (u ◇ (sq v6))))) ◇ ((sq y) ◇ ((sq z) ◇ u)))) ◇ (((sq v7) ◇ ((sq ((sq v5) ◇ (u ◇ (sq v6)))) ◇ ((sq v5) ◇ (u ◇ (sq v6))))) ◇ (sq v5))) = ((sq y) ◇ ((sq z) ◇ u)) := by intro x y z u v5 v6 v7; exact superpose p321 p360
  have p362 : ∀ (x u y z v7 v5 v6 : G), (((sq x) ◇ (u ◇ ((sq y) ◇ ((sq z) ◇ u)))) ◇ (((sq v7) ◇ ((sq ((sq v5) ◇ (u ◇ (sq v6)))) ◇ ((sq v5) ◇ (u ◇ (sq v6))))) ◇ (sq v5))) = ((sq y) ◇ ((sq z) ◇ u)) := by intro x u y z v7 v5 v6; exact superpose p343 p361
  have p363 : ∀ (x y z u w v5 : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq u) ◇ y)))) ◇ ((sq w) ◇ (y ◇ (sq v5)))) = ((sq z) ◇ ((sq u) ◇ y)) := by intro x y z u w v5; exact superpose p343 p362
  have p364 : ∀ (x y z u w v5 v6 : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (((sq u) ◇ ((sq w) ◇ (v5 ◇ ((sq v6) ◇ ((sq v5) ◇ v5))))) ◇ (sq u))))) ◇ (sq u)) = (sq ((sq z) ◇ (((sq u) ◇ ((sq w) ◇ (v5 ◇ ((sq v6) ◇ ((sq v5) ◇ v5))))) ◇ (sq u)))) := by intro x y z u w v5 v6; exact superpose p306 p351
  have p365 : ∀ (x y z v5 v6 u w : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ (v5 ◇ ((sq v6) ◇ ((sq v5) ◇ v5)))))) ◇ (sq u)) = (sq ((sq z) ◇ (((sq u) ◇ ((sq w) ◇ (v5 ◇ ((sq v6) ◇ ((sq v5) ◇ v5))))) ◇ (sq u)))) := by intro x y z v5 v6 u w; exact superpose p343 p364
  have p366 : ∀ (z v5 v6 u w : G), ((sq z) ◇ (v5 ◇ ((sq v6) ◇ ((sq v5) ◇ v5)))) = (sq ((sq z) ◇ (((sq u) ◇ ((sq w) ◇ (v5 ◇ ((sq v6) ◇ ((sq v5) ◇ v5))))) ◇ (sq u)))) := by intro z v5 v6 u w; exact superpose p343 p365
  have p367 : ∀ (z v5 v6 : G), ((sq z) ◇ (v5 ◇ ((sq v6) ◇ ((sq v5) ◇ v5)))) = (sq ((sq z) ◇ (v5 ◇ ((sq v6) ◇ ((sq v5) ◇ v5))))) := by intro z v5 v6; exact superpose p343 p366
  have p368 : ∀ (x y z : G), (sq ((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y))))) = ((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) := by intro x y z; symm; apply p367
  have p369 : ∀ (x y z u w v5 v6 : G), (((sq x) ◇ ((((sq y) ◇ (z ◇ ((sq u) ◇ ((sq z) ◇ z)))) ◇ (sq w)) ◇ v5)) ◇ (v5 ◇ (sq v6))) = (sq v5) := by intro x y z u w v5 v6; exact superpose p358 p345
  have p370 : ∀ (x y z u w v5 v6 v7 : G), (((sq x) ◇ ((((sq y) ◇ (z ◇ ((sq u) ◇ ((sq z) ◇ z)))) ◇ (sq w)) ◇ ((sq y) ◇ (z ◇ ((sq u) ◇ ((sq z) ◇ z)))))) ◇ (((sq y) ◇ (z ◇ ((sq u) ◇ ((sq z) ◇ z)))) ◇ ((sq v5) ◇ ((sq v6) ◇ (sq v7))))) = (sq v5) := by intro x y z u w v5 v6 v7; exact superpose p358 p355
  have p371 : ∀ (x y z u w v5 v7 : G), (((sq x) ◇ ((((sq y) ◇ (z ◇ ((sq u) ◇ ((sq z) ◇ z)))) ◇ (sq w)) ◇ ((sq y) ◇ (z ◇ ((sq u) ◇ ((sq z) ◇ z)))))) ◇ (((sq y) ◇ (z ◇ ((sq u) ◇ ((sq z) ◇ z)))) ◇ ((sq v5) ◇ (sq v7)))) = (sq v5) := by intro x y z u w v5 v7; exact superpose p321 p370
  have p372 : ∀ (x y z u w v7 v5 : G), (((sq x) ◇ ((((sq y) ◇ (z ◇ ((sq u) ◇ ((sq z) ◇ z)))) ◇ (sq w)) ◇ ((sq y) ◇ (z ◇ ((sq u) ◇ ((sq z) ◇ z)))))) ◇ (((sq y) ◇ (z ◇ ((sq u) ◇ ((sq z) ◇ z)))) ◇ (sq v7))) = (sq v5) := by intro x y z u w v7 v5; exact superpose p321 p371
  have p373 : ∀ (y z u v5 : G), (sq ((sq y) ◇ (z ◇ ((sq u) ◇ ((sq z) ◇ z))))) = (sq v5) := by intro y z u v5; exact superpose p369 p372
  have p374 : ∀ (x y z u : G), ((sq x) ◇ (y ◇ ((sq z) ◇ ((sq y) ◇ y)))) = (sq u) := by intro x y z u; exact superpose p368 p373
  have p375 : ∀ (x y z u w : G), ((sq x) ◇ (y ◇ ((sq z) ◇ ((sq u) ◇ y)))) = (sq w) := by intro x y z u w; exact superpose p332 p374
  have p376 : ∀ (x y z u w : G), (((sq x) ◇ (sq y)) ◇ (sq z)) = (u ◇ ((sq w) ◇ ((sq u) ◇ u))) := by intro x y z u w; exact superpose p374 p343
  have p377 : ∀ (y z u w : G), ((sq y) ◇ (sq z)) = (u ◇ ((sq w) ◇ ((sq u) ◇ u))) := by intro y z u w; exact superpose p321 p376
  have p378 : ∀ (z u w : G), (sq z) = (u ◇ ((sq w) ◇ ((sq u) ◇ u))) := by intro z u w; exact superpose p321 p377
  have p379 : ∀ (x y z : G), (x ◇ ((sq y) ◇ ((sq x) ◇ x))) = (sq z) := by intro x y z; symm; apply p378
  have p380 : ∀ (x y z u : G), (x ◇ ((sq y) ◇ ((sq z) ◇ x))) = (sq u) := by intro x y z u; exact superpose p332 p379
  have p381 : ∀ (x y z u : G), (((sq x) ◇ (sq y)) ◇ (((sq z) ◇ (z ◇ (sq z))) ◇ (sq z))) = ((sq u) ◇ ((sq z) ◇ z)) := by intro x y z u; exact superpose p380 p311
  have p382 : ∀ (x y z : G), ((sq x) ◇ (((sq y) ◇ (y ◇ (sq y))) ◇ (sq y))) = ((sq z) ◇ ((sq y) ◇ y)) := by intro x y z; exact superpose p321 p381
  have p383 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ ((sq z) ◇ z))) ◇ (sq u)) = (((sq z) ◇ (z ◇ (sq z))) ◇ (sq z)) := by intro x y z u; exact superpose p382 p343
  have p384 : ∀ (z : G), ((sq z) ◇ z) = (((sq z) ◇ (z ◇ (sq z))) ◇ (sq z)) := by intro z; exact superpose p343 p383
  have p385 : ∀ (x : G), (((sq x) ◇ (x ◇ (sq x))) ◇ (sq x)) = ((sq x) ◇ x) := by intro x; symm; apply p384
  have p386 : ∀ (x y : G), (((sq x) ◇ (y ◇ (sq y))) ◇ (sq y)) = ((sq y) ◇ y) := by intro x y; exact superpose p332 p385
  have p387 : ∀ (x y z : G), (((sq x) ◇ (y ◇ (sq z))) ◇ (sq y)) = ((sq y) ◇ y) := by intro x y z; exact superpose p332 p386
  have p388 : ∀ (x y z u : G), (((sq x) ◇ ((sq y) ◇ y)) ◇ (sq ((sq z) ◇ (y ◇ (sq u))))) = ((sq ((sq z) ◇ (y ◇ (sq u)))) ◇ ((sq z) ◇ (y ◇ (sq u)))) := by intro x y z u; exact superpose p387 p387
  have p389 : ∀ (y z u : G), y = ((sq ((sq z) ◇ (y ◇ (sq u)))) ◇ ((sq z) ◇ (y ◇ (sq u)))) := by intro y z u; exact superpose p343 p388
  have p390 : ∀ (x y z : G), ((sq ((sq x) ◇ (y ◇ (sq z)))) ◇ ((sq x) ◇ (y ◇ (sq z)))) = y := by intro x y z; symm; apply p389
  have p392 : ∀ (x y z u w v5 v6 : G), (((sq x) ◇ (y ◇ ((sq z) ◇ ((sq u) ◇ y)))) ◇ ((sq w) ◇ (v5 ◇ (sq v6)))) = v5 := by intro x y z u w v5 v6; exact superpose p375 p390
  have p393 : ∀ (y z u : G), y = ((sq z) ◇ ((sq u) ◇ y)) := by intro y z u; exact superpose p392 p363
  have p394 : ∀ (x y z : G), ((sq x) ◇ ((sq y) ◇ z)) = z := by intro x y z; symm; apply p393
  have p395 : ∀ (x y w v5 v6 : G), (((sq x) ◇ (y ◇ y)) ◇ ((sq w) ◇ (v5 ◇ (sq v6)))) = v5 := by intro x y w v5 v6; exact superpose p394 p392
  have p396 : ∀ (x y w v5 v6 : G), (((sq x) ◇ (sq y)) ◇ ((sq w) ◇ (v5 ◇ (sq v6)))) = v5 := by intro x y w v5 v6; exact superpose p3 p395
  have p397 : ∀ (y w v5 v6 : G), ((sq y) ◇ ((sq w) ◇ (v5 ◇ (sq v6)))) = v5 := by intro y w v5 v6; exact superpose p321 p396
  have p398 : ∀ (x y : G), (x ◇ (sq y)) = x := by intro x y; exact superpose p394 p397
  have p401 : ∀ (x y u w : G), (((sq x) ◇ (y ◇ y)) ◇ (((sq u) ◇ w) ◇ (y ◇ w))) = y := by intro x y u w; exact superpose p398 p342
  have p402 : ∀ (x y u w : G), (((sq x) ◇ (sq y)) ◇ (((sq u) ◇ w) ◇ (y ◇ w))) = y := by intro x y u w; exact superpose p3 p401
  have p403 : ∀ (x y z u : G), ((sq x) ◇ (((sq y) ◇ z) ◇ (u ◇ z))) = u := by intro x y z u; exact superpose p398 p402
  exact ⟨p398, p321, p403⟩

theorem identities102744082 {G : Type*} [Magma G] (h : Equation102744082 G) :
    Equation11 G ∧ Equation40 G ∧
    (∀ x y z u : G, (x ◇ x) ◇ (((y ◇ y) ◇ z) ◇ (u ◇ z)) = u) := by
  obtain ⟨unit, prod, cancel⟩ := certificate102744082 h (fun x => x ◇ x) (fun _ => rfl)
  exact ⟨fun x y => (unit x y).symm, fun x y => (unit (x ◇ x) y).symm.trans (prod x y), cancel⟩

theorem rightInjective102744082 {G : Type*} [Magma G] (h : Equation102744082 G) (z : G) :
    Function.Injective (fun x : G => x ◇ z) := by
  intro u v huv
  have cancel := (identities102744082 h).2.2 z z z
  exact (cancel u).symm.trans
    ((congrArg (fun t => (z ◇ z) ◇ (((z ◇ z) ◇ z) ◇ t)) huv).trans (cancel v))

end HNAllLaws.Middle

#print axioms HNAllLaws.Middle.identities102744082
#print axioms HNAllLaws.Middle.rightInjective102744082

namespace HNAllLaws

theorem Equation102744082_implies_Equation42323216 (G : Type*) [Magma G]
    (h : Equation102744082 G) : Equation42323216 G := by
  intro x y z
  obtain ⟨unit, square, cancel⟩ := Middle.identities102744082 h
  let e := y ◇ y
  let J (a : G) := e ◇ a
  have sq (a : G) : a ◇ a = e := square a y
  have ru (a : G) : a ◇ e = a := (unit a y).symm
  have inv (a : G) : J (J a) = a := by
    simpa only [J, e, ru] using cancel y y e a
  have eval (c a : G) : J c ◇ (a ◇ c) = J a := by
    have q := congrArg J (cancel y y c a)
    change J (J (J c ◇ (a ◇ c))) = J a at q
    simpa only [inv] using q
  have solveLeft (a b : G) : J (a ◇ b) ◇ J a = b := by
    simpa only [eval b a, inv] using eval (a ◇ b) (J b)
  have linj (a : G) : Function.Injective (fun b => a ◇ b) := by
    intro b c eq
    simpa only [solveLeft] using congrArg (fun t => J t ◇ J a) eq
  have cancelRight (a b : G) : (a ◇ J b) ◇ b = a := by
    apply linj a
    have he := (h e y a (J b)).symm
    rw [sq y, ru] at he
    change J (J a) ◇ ((a ◇ J b) ◇ J (J b)) = e at he
    rw [inv a, inv b] at he
    exact he.trans (sq a).symm
  have flip (a b : G) : J (b ◇ a) = a ◇ b := by
    have t : (b ◇ a) ◇ J a = b := by
      simpa only [inv] using cancelRight b (J a)
    simpa only [inv, t] using (eval (J a) (b ◇ a)).symm
  have ward (a b c : G) : (a ◇ c) ◇ (b ◇ c) = a ◇ b := by
    have hab := h b y a c
    change b = J ((b ◇ a) ◇ b) ◇ ((a ◇ c) ◇ (b ◇ c)) at hab
    have q := solveLeft (J ((b ◇ a) ◇ b)) ((a ◇ c) ◇ (b ◇ c))
    rw [← hab, inv, eval, flip] at q
    exact q.symm
  change x = y ◇ ((J x ◇ z) ◇ (J y ◇ z))
  rw [ward]
  simpa only [inv] using (eval (J y) (J x)).symm

end HNAllLaws

#print axioms HNAllLaws.Equation102744082_implies_Equation42323216
