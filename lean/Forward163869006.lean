import equational_theories.HNAllLaws.Laws
import equational_theories.Superposition
import Mathlib.Tactic.ByContra

namespace HNAllLaws.Middle

private theorem certificate163869006 {G : Type*} [Magma G] (h : Equation163869006 G)
    (sq : G → G) (hsq : ∀ x, sq x = x ◇ x) : ∀ x y, sq x = sq y := by
  have p2 : ∀ (x : G), (sq x) = (x ◇ x) := hsq
  have p3 : ∀ (x : G), (x ◇ x) = (sq x) := by intro x; symm; apply p2
  have p4 : ∀ (x y z u : G), x = ((((y ◇ y) ◇ (((z ◇ x) ◇ u) ◇ x)) ◇ (x ◇ z)) ◇ u) := h
  have p5 : ∀ (x y z u : G), x = ((((sq y) ◇ (((z ◇ x) ◇ u) ◇ x)) ◇ (x ◇ z)) ◇ u) := by intro x y z u; exact superpose p3 p4
  have p6 : ∀ (x y z u : G), ((((sq x) ◇ (((y ◇ z) ◇ u) ◇ z)) ◇ (z ◇ y)) ◇ u) = z := by intro x y z u; symm; apply p5
  have p10 : ∀ (x y z : G), ((((sq x) ◇ (((sq y) ◇ z) ◇ y)) ◇ (y ◇ y)) ◇ z) = y := by intro x y z; exact superpose p3 p6
  have p11 : ∀ (x y z : G), ((((sq x) ◇ (((sq y) ◇ z) ◇ y)) ◇ (sq y)) ◇ z) = y := by intro x y z; exact superpose p3 p10
  have p12 : ∀ (x y z : G), ((((sq x) ◇ ((sq (y ◇ z)) ◇ z)) ◇ (z ◇ y)) ◇ (y ◇ z)) = z := by intro x y z; exact superpose p3 p6
  have p13 : ∀ (x y : G), ((((sq x) ◇ ((sq (sq y)) ◇ y)) ◇ (sq y)) ◇ (sq y)) = y := by intro x y; exact superpose p3 p11
  have p14 : ∀ (x y z u w : G), ((((sq x) ◇ ((y ◇ z) ◇ u)) ◇ (u ◇ (((sq w) ◇ (((sq y) ◇ u) ◇ y)) ◇ (sq y)))) ◇ z) = u := by intro x y z u w; exact superpose p11 p6
  have p15 : ∀ (x y z u : G), ((((sq x) ◇ (y ◇ (sq y))) ◇ ((sq y) ◇ ((sq z) ◇ (((sq y) ◇ u) ◇ y)))) ◇ u) = (sq y) := by intro x y z u; exact superpose p11 p6
  have p16 : ∀ (x y z u : G), ((((sq x) ◇ ((y ◇ z) ◇ (sq y))) ◇ ((sq y) ◇ (((sq u) ◇ ((sq (sq y)) ◇ y)) ◇ (sq y)))) ◇ z) = (sq y) := by intro x y z u; exact superpose p13 p6
  have p17 : ∀ (x y z u : G), ((((sq x) ◇ (y ◇ (y ◇ z))) ◇ ((y ◇ z) ◇ ((sq u) ◇ ((sq (z ◇ y)) ◇ y)))) ◇ (z ◇ y)) = (y ◇ z) := by intro x y z u; exact superpose p12 p6
  have p18 : ∀ (x y z : G), ((((sq x) ◇ ((sq y) ◇ (sq y))) ◇ ((sq y) ◇ (((sq z) ◇ ((sq (sq y)) ◇ y)) ◇ (sq y)))) ◇ ((((sq z) ◇ ((sq (sq y)) ◇ y)) ◇ (sq y)) ◇ (sq y))) = (sq y) := by intro x y z; exact superpose p13 p12
  have p19 : ∀ (x y z : G), ((((sq x) ◇ (sq (sq y))) ◇ ((sq y) ◇ (((sq z) ◇ ((sq (sq y)) ◇ y)) ◇ (sq y)))) ◇ ((((sq z) ◇ ((sq (sq y)) ◇ y)) ◇ (sq y)) ◇ (sq y))) = (sq y) := by intro x y z; exact superpose p3 p18
  have p20 : ∀ (x y z : G), ((((sq x) ◇ (sq (sq y))) ◇ ((sq y) ◇ (((sq z) ◇ ((sq (sq y)) ◇ y)) ◇ (sq y)))) ◇ y) = (sq y) := by intro x y z; exact superpose p13 p19
  have p21 : ∀ (x : G), ((sq ((sq (sq x)) ◇ (((sq x) ◇ (((sq (sq x)) ◇ (sq (sq x))) ◇ (sq x))) ◇ (sq (sq x))))) ◇ (((sq (sq x)) ◇ (sq (sq x))) ◇ (sq x))) = (sq (sq x)) := by intro x; exact superpose p3 p14
  have p22 : ∀ (x : G), ((sq ((sq (sq x)) ◇ (((sq x) ◇ ((sq (sq (sq x))) ◇ (sq x))) ◇ (sq (sq x))))) ◇ (((sq (sq x)) ◇ (sq (sq x))) ◇ (sq x))) = (sq (sq x)) := by intro x; exact superpose p3 p21
  have p23 : ∀ (x : G), ((sq ((sq (sq x)) ◇ (((sq x) ◇ ((sq (sq (sq x))) ◇ (sq x))) ◇ (sq (sq x))))) ◇ ((sq (sq (sq x))) ◇ (sq x))) = (sq (sq x)) := by intro x; exact superpose p3 p22
  have p24 : ∀ (x : G), (((sq (sq x)) ◇ (sq (sq x))) ◇ (sq (sq x))) = (sq x) := by intro x; exact superpose p23 p13
  have p25 : ∀ (x : G), ((sq (sq (sq x))) ◇ (sq (sq x))) = (sq x) := by intro x; exact superpose p3 p24
  have p26 : ∀ (x y : G), ((((sq x) ◇ (sq (sq (sq y)))) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq y))))) ◇ (sq y)) = (sq (sq y)) := by intro x y; exact superpose p23 p20
  have p27 : ∀ (x y : G), ((((sq x) ◇ (sq (sq (sq y)))) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))) ◇ (sq y)) = (sq (sq y)) := by intro x y; exact superpose p3 p26
  have p28 : ∀ (x y z : G), ((((sq x) ◇ (((sq y) ◇ z) ◇ (sq (sq y)))) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq y))))) ◇ z) = (sq (sq y)) := by intro x y z; exact superpose p23 p16
  have p29 : ∀ (x y z : G), ((((sq x) ◇ (((sq y) ◇ z) ◇ (sq (sq y)))) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))) ◇ z) = (sq (sq y)) := by intro x y z; exact superpose p3 p28
  have p30 : ∀ (x y z : G), ((((sq x) ◇ ((((sq (sq y)) ◇ (sq (sq (sq y)))) ◇ z) ◇ (sq (sq (sq y))))) ◇ (sq y)) ◇ z) = (sq (sq (sq y))) := by intro x y z; exact superpose p25 p6
  have p31 : ∀ (x y : G), (((sq x) ◇ ((sq x) ◇ (((sq y) ◇ ((sq (sq x)) ◇ x)) ◇ (sq x)))) ◇ x) = (sq x) := by intro x y; exact superpose p25 p20
  have p32 : ∀ (x y z : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ ((sq y) ◇ (((sq z) ◇ ((sq (sq y)) ◇ y)) ◇ (sq y)))) = y := by intro x y z; exact superpose p31 p11
  have p33 : ∀ (x : G), (((sq (sq x)) ◇ ((sq (sq x)) ◇ ((sq (sq x)) ◇ (sq (sq x))))) ◇ (sq x)) = (sq (sq x)) := by intro x; exact superpose p23 p31
  have p34 : ∀ (x : G), (((sq (sq x)) ◇ ((sq (sq x)) ◇ (sq (sq (sq x))))) ◇ (sq x)) = (sq (sq x)) := by intro x; exact superpose p3 p33
  have p35 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq (sq y))) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))) = (sq y) := by intro x y; exact superpose p34 p11
  have p36 : ∀ (x y : G), ((((sq x) ◇ ((sq (sq (sq y))) ◇ (sq y))) ◇ ((sq y) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))))) ◇ (((sq (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))) ◇ (sq y))) = (sq y) := by intro x y; exact superpose p34 p12
  have p37 : ∀ (x y : G), ((((sq x) ◇ ((sq (sq (sq y))) ◇ (sq y))) ◇ ((sq y) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p34 p36
  have p38 : ∀ (x : G), (((sq (sq (sq x))) ◇ (sq (sq x))) ◇ ((sq (sq x)) ◇ (sq (sq (sq x))))) = (sq x) := by intro x; exact superpose p3 p35
  have p39 : ∀ (x : G), ((sq x) ◇ ((sq (sq x)) ◇ (sq (sq (sq x))))) = (sq x) := by intro x; exact superpose p25 p38
  have p40 : ∀ (x : G), (((sq x) ◇ (sq (sq x))) ◇ ((sq (sq x)) ◇ (sq (sq (sq x))))) = (sq x) := by intro x; exact superpose p25 p35
  have p41 : ∀ (x y z : G), ((((sq x) ◇ (((((sq (sq y)) ◇ (sq (sq (sq y)))) ◇ (sq y)) ◇ z) ◇ (sq y))) ◇ (sq y)) ◇ z) = (sq y) := by intro x y z; exact superpose p39 p6
  have p42 : ∀ (x y : G), ((((sq x) ◇ ((sq (((sq (sq y)) ◇ (sq (sq (sq y)))) ◇ (sq y))) ◇ (sq y))) ◇ (sq y)) ◇ (((sq (sq y)) ◇ (sq (sq (sq y)))) ◇ (sq y))) = (sq y) := by intro x y; exact superpose p39 p12
  have p43 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq (sq x))) ◇ ((sq y) ◇ (((sq (sq (sq x))) ◇ z) ◇ (sq (sq x)))))) ◇ z) = (sq (sq (sq x))) := by intro x y z; exact superpose p39 p15
  have p44 : ∀ (x y : G), ((((sq x) ◇ ((sq y) ◇ (sq (sq y)))) ◇ ((sq (sq y)) ◇ (sq y))) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))) = (sq (sq y)) := by intro x y; exact superpose p40 p6
  have p45 : ∀ (x : G), ((sq ((sq (sq x)) ◇ (sq (sq (sq x))))) ◇ (sq x)) = (sq (sq x)) := by intro x; exact superpose p3 p27
  have p46 : ∀ (x y : G), (((sq (sq x)) ◇ (sq x)) ◇ ((sq x) ◇ (((sq y) ◇ ((sq (sq x)) ◇ x)) ◇ (sq x)))) = x := by intro x y; exact superpose p3 p32
  have p47 : ∀ (x y : G), ((((sq x) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))) ◇ (sq y)) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq (sq y)))))) = (sq (sq (sq y))) := by intro x y; exact superpose p40 p30
  have p48 : ∀ (x y z : G), ((((sq x) ◇ (sq (sq (sq y)))) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ ((sq z) ◇ (((sq (sq (sq y))) ◇ (sq (sq y))) ◇ (sq (sq y)))))) = (sq (sq y)) := by intro x y z; exact superpose p43 p29
  have p49 : ∀ (x y z : G), ((((sq x) ◇ (sq (sq (sq y)))) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ ((sq z) ◇ ((sq y) ◇ (sq (sq y)))))) = (sq (sq y)) := by intro x y z; exact superpose p25 p48
  have p50 : ∀ (x : G), (((sq x) ◇ ((sq (sq (sq x))) ◇ (sq (sq x)))) ◇ ((sq (sq (sq x))) ◇ (sq (sq (sq (sq x)))))) = (sq (sq (sq x))) := by intro x; exact superpose p39 p44
  have p51 : ∀ (x : G), (((sq x) ◇ (sq x)) ◇ ((sq (sq (sq x))) ◇ (sq (sq (sq (sq x)))))) = (sq (sq (sq x))) := by intro x; exact superpose p25 p50
  have p52 : ∀ (x : G), ((sq (sq x)) ◇ ((sq (sq (sq x))) ◇ (sq (sq (sq (sq x)))))) = (sq (sq (sq x))) := by intro x; exact superpose p3 p51
  have p53 : ∀ (x : G), (sq (sq x)) = (sq (sq (sq x))) := by intro x; exact superpose p39 p52
  have p54 : ∀ (x : G), (sq (sq (sq x))) = (sq (sq x)) := by intro x; symm; apply p53
  have p55 : ∀ (x y z : G), ((((sq x) ◇ (sq (sq y))) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))) ◇ ((sq (sq (sq y))) ◇ ((sq z) ◇ ((sq y) ◇ (sq (sq y)))))) = (sq (sq y)) := by intro x y z; exact superpose p54 p49
  have p56 : ∀ (x y z : G), ((((sq x) ◇ (sq (sq y))) ◇ ((sq (sq y)) ◇ (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ ((sq z) ◇ ((sq y) ◇ (sq (sq y)))))) = (sq (sq y)) := by intro x y z; exact superpose p54 p55
  have p57 : ∀ (x y z : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq (sq (sq y)))) ◇ ((sq (sq (sq y))) ◇ ((sq z) ◇ ((sq y) ◇ (sq (sq y)))))) = (sq (sq y)) := by intro x y z; exact superpose p3 p56
  have p58 : ∀ (x y z : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq (sq y))) ◇ ((sq (sq (sq y))) ◇ ((sq z) ◇ ((sq y) ◇ (sq (sq y)))))) = (sq (sq y)) := by intro x y z; exact superpose p54 p57
  have p59 : ∀ (x y z : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq (sq y))) ◇ ((sq (sq y)) ◇ ((sq z) ◇ ((sq y) ◇ (sq (sq y)))))) = (sq (sq y)) := by intro x y z; exact superpose p54 p58
  have p60 : ∀ (x y : G), ((((sq x) ◇ ((sq (sq y)) ◇ (sq (sq y)))) ◇ (sq y)) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq (sq y)))))) = (sq (sq (sq y))) := by intro x y; exact superpose p54 p47
  have p61 : ∀ (x y : G), ((((sq x) ◇ (sq (sq (sq y)))) ◇ (sq y)) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq (sq y)))))) = (sq (sq (sq y))) := by intro x y; exact superpose p3 p60
  have p62 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq y)) ◇ ((sq (sq (sq y))) ◇ (sq (sq (sq (sq y)))))) = (sq (sq (sq y))) := by intro x y; exact superpose p54 p61
  have p63 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq (sq (sq y)))))) = (sq (sq (sq y))) := by intro x y; exact superpose p54 p62
  have p64 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))) = (sq (sq (sq y))) := by intro x y; exact superpose p54 p63
  have p65 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq y)))) = (sq (sq (sq y))) := by intro x y; exact superpose p54 p64
  have p66 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq y)) ◇ (sq (sq (sq y)))) = (sq (sq (sq y))) := by intro x y; exact superpose p3 p65
  have p67 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq y)) ◇ (sq (sq y))) = (sq (sq (sq y))) := by intro x y; exact superpose p54 p66
  have p68 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq y)) ◇ (sq (sq y))) = (sq (sq y)) := by intro x y; exact superpose p54 p67
  have p69 : ∀ (x : G), ((sq ((sq (sq x)) ◇ (sq (sq x)))) ◇ (sq x)) = (sq (sq x)) := by intro x; exact superpose p54 p45
  have p70 : ∀ (x : G), ((sq (sq (sq (sq x)))) ◇ (sq x)) = (sq (sq x)) := by intro x; exact superpose p3 p69
  have p71 : ∀ (x : G), ((sq (sq (sq x))) ◇ (sq x)) = (sq (sq x)) := by intro x; exact superpose p54 p70
  have p72 : ∀ (x : G), ((sq (sq x)) ◇ (sq x)) = (sq (sq x)) := by intro x; exact superpose p54 p71
  have p73 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq x)) ◇ ((sq y) ◇ (((sq (sq (sq x))) ◇ z) ◇ (sq (sq x)))))) ◇ z) = (sq (sq (sq x))) := by intro x y z; exact superpose p54 p43
  have p74 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq x)) ◇ ((sq y) ◇ (((sq (sq x)) ◇ z) ◇ (sq (sq x)))))) ◇ z) = (sq (sq (sq x))) := by intro x y z; exact superpose p54 p73
  have p75 : ∀ (x y z : G), (((sq x) ◇ ((sq (sq x)) ◇ ((sq y) ◇ (((sq (sq x)) ◇ z) ◇ (sq (sq x)))))) ◇ z) = (sq (sq x)) := by intro x y z; exact superpose p54 p74
  have p76 : ∀ (x y : G), ((((sq x) ◇ ((sq (((sq (sq y)) ◇ (sq (sq y))) ◇ (sq y))) ◇ (sq y))) ◇ (sq y)) ◇ (((sq (sq y)) ◇ (sq (sq (sq y)))) ◇ (sq y))) = (sq y) := by intro x y; exact superpose p54 p42
  have p77 : ∀ (x y : G), ((((sq x) ◇ ((sq ((sq (sq (sq y))) ◇ (sq y))) ◇ (sq y))) ◇ (sq y)) ◇ (((sq (sq y)) ◇ (sq (sq (sq y)))) ◇ (sq y))) = (sq y) := by intro x y; exact superpose p3 p76
  have p78 : ∀ (x y : G), ((((sq x) ◇ ((sq ((sq (sq y)) ◇ (sq y))) ◇ (sq y))) ◇ (sq y)) ◇ (((sq (sq y)) ◇ (sq (sq (sq y)))) ◇ (sq y))) = (sq y) := by intro x y; exact superpose p54 p77
  have p79 : ∀ (x y : G), ((((sq x) ◇ ((sq (sq (sq y))) ◇ (sq y))) ◇ (sq y)) ◇ (((sq (sq y)) ◇ (sq (sq (sq y)))) ◇ (sq y))) = (sq y) := by intro x y; exact superpose p72 p78
  have p80 : ∀ (x y : G), ((((sq x) ◇ ((sq (sq y)) ◇ (sq y))) ◇ (sq y)) ◇ (((sq (sq y)) ◇ (sq (sq (sq y)))) ◇ (sq y))) = (sq y) := by intro x y; exact superpose p54 p79
  have p81 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq y)) ◇ (((sq (sq y)) ◇ (sq (sq (sq y)))) ◇ (sq y))) = (sq y) := by intro x y; exact superpose p72 p80
  have p82 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq y)) ◇ (((sq (sq y)) ◇ (sq (sq y))) ◇ (sq y))) = (sq y) := by intro x y; exact superpose p54 p81
  have p83 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq y)) ◇ ((sq (sq (sq y))) ◇ (sq y))) = (sq y) := by intro x y; exact superpose p3 p82
  have p84 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq y)) ◇ ((sq (sq y)) ◇ (sq y))) = (sq y) := by intro x y; exact superpose p54 p83
  have p85 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ (sq y)) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p72 p84
  have p86 : ∀ (x : G), (sq (sq x)) = (sq x) := by intro x; exact superpose p68 p85
  have p87 : ∀ (x y z : G), ((((sq x) ◇ (((((sq y) ◇ (sq (sq (sq y)))) ◇ (sq y)) ◇ z) ◇ (sq y))) ◇ (sq y)) ◇ z) = (sq y) := by intro x y z; exact superpose p86 p41
  have p88 : ∀ (x y z : G), ((((sq x) ◇ (((((sq y) ◇ (sq (sq y))) ◇ (sq y)) ◇ z) ◇ (sq y))) ◇ (sq y)) ◇ z) = (sq y) := by intro x y z; exact superpose p86 p87
  have p89 : ∀ (x y z : G), ((((sq x) ◇ (((((sq y) ◇ (sq y)) ◇ (sq y)) ◇ z) ◇ (sq y))) ◇ (sq y)) ◇ z) = (sq y) := by intro x y z; exact superpose p86 p88
  have p90 : ∀ (x y z : G), ((((sq x) ◇ ((((sq (sq y)) ◇ (sq y)) ◇ z) ◇ (sq y))) ◇ (sq y)) ◇ z) = (sq y) := by intro x y z; exact superpose p3 p89
  have p91 : ∀ (x y z : G), ((((sq x) ◇ ((((sq y) ◇ (sq y)) ◇ z) ◇ (sq y))) ◇ (sq y)) ◇ z) = (sq y) := by intro x y z; exact superpose p86 p90
  have p92 : ∀ (x y z : G), ((((sq x) ◇ (((sq (sq y)) ◇ z) ◇ (sq y))) ◇ (sq y)) ◇ z) = (sq y) := by intro x y z; exact superpose p3 p91
  have p93 : ∀ (x y z : G), ((((sq x) ◇ (((sq y) ◇ z) ◇ (sq y))) ◇ (sq y)) ◇ z) = (sq y) := by intro x y z; exact superpose p86 p92
  have p94 : ∀ (x y : G), ((((sq x) ◇ ((sq (sq y)) ◇ (sq y))) ◇ ((sq y) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p86 p37
  have p95 : ∀ (x y : G), ((((sq x) ◇ ((sq y) ◇ (sq y))) ◇ ((sq y) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p86 p94
  have p96 : ∀ (x y : G), ((((sq x) ◇ (sq (sq y))) ◇ ((sq y) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p3 p95
  have p97 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq (sq y)) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p86 p96
  have p98 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ ((sq (sq y)) ◇ (sq (sq (sq y))))))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p86 p97
  have p99 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ ((sq y) ◇ (sq (sq (sq y))))))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p86 p98
  have p100 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ ((sq y) ◇ (sq (sq y)))))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p86 p99
  have p101 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ ((sq y) ◇ (sq y))))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p86 p100
  have p102 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ (sq (sq y))))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p3 p101
  have p103 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ (sq y)))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p86 p102
  have p104 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ ((sq y) ◇ (sq (sq y)))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p3 p103
  have p105 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ ((sq y) ◇ (sq y))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p86 p104
  have p106 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ (sq (sq y))) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p3 p105
  have p107 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ (sq (sq y))) = (sq y) := by intro x y; exact superpose p86 p106
  have p108 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ (sq y)) = (sq y) := by intro x y; exact superpose p86 p107
  have p109 : ∀ (x y : G), (((sq x) ◇ (sq x)) ◇ ((sq x) ◇ (((sq y) ◇ ((sq (sq x)) ◇ x)) ◇ (sq x)))) = x := by intro x y; exact superpose p86 p46
  have p110 : ∀ (x y : G), ((sq (sq x)) ◇ ((sq x) ◇ (((sq y) ◇ ((sq (sq x)) ◇ x)) ◇ (sq x)))) = x := by intro x y; exact superpose p3 p109
  have p111 : ∀ (x y : G), ((sq x) ◇ ((sq x) ◇ (((sq y) ◇ ((sq (sq x)) ◇ x)) ◇ (sq x)))) = x := by intro x y; exact superpose p86 p110
  have p112 : ∀ (x y : G), ((sq x) ◇ ((sq x) ◇ (((sq y) ◇ ((sq x) ◇ x)) ◇ (sq x)))) = x := by intro x y; exact superpose p86 p111
  have p113 : ∀ (x y z : G), (((sq x) ◇ ((sq x) ◇ ((sq y) ◇ (((sq (sq x)) ◇ z) ◇ (sq (sq x)))))) ◇ z) = (sq (sq x)) := by intro x y z; exact superpose p86 p75
  have p114 : ∀ (x y z : G), (((sq x) ◇ ((sq x) ◇ ((sq y) ◇ (((sq x) ◇ z) ◇ (sq (sq x)))))) ◇ z) = (sq (sq x)) := by intro x y z; exact superpose p86 p113
  have p115 : ∀ (x y z : G), (((sq x) ◇ ((sq x) ◇ ((sq y) ◇ (((sq x) ◇ z) ◇ (sq x))))) ◇ z) = (sq (sq x)) := by intro x y z; exact superpose p86 p114
  have p116 : ∀ (x y z : G), (((sq x) ◇ ((sq x) ◇ ((sq y) ◇ (((sq x) ◇ z) ◇ (sq x))))) ◇ z) = (sq x) := by intro x y z; exact superpose p86 p115
  have p117 : ∀ (x y z : G), ((((sq x) ◇ (sq y)) ◇ (sq (sq y))) ◇ ((sq (sq y)) ◇ ((sq z) ◇ ((sq y) ◇ (sq (sq y)))))) = (sq (sq y)) := by intro x y z; exact superpose p86 p59
  have p118 : ∀ (x y z : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ ((sq (sq y)) ◇ ((sq z) ◇ ((sq y) ◇ (sq (sq y)))))) = (sq (sq y)) := by intro x y z; exact superpose p86 p117
  have p119 : ∀ (x y z : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ ((sq y) ◇ ((sq z) ◇ ((sq y) ◇ (sq (sq y)))))) = (sq (sq y)) := by intro x y z; exact superpose p86 p118
  have p120 : ∀ (x y z : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ ((sq y) ◇ ((sq z) ◇ ((sq y) ◇ (sq y))))) = (sq (sq y)) := by intro x y z; exact superpose p86 p119
  have p121 : ∀ (x y z : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ ((sq y) ◇ ((sq z) ◇ (sq (sq y))))) = (sq (sq y)) := by intro x y z; exact superpose p3 p120
  have p122 : ∀ (x y z : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) = (sq (sq y)) := by intro x y z; exact superpose p86 p121
  have p123 : ∀ (x y z : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ ((sq y) ◇ ((sq z) ◇ (sq y)))) = (sq y) := by intro x y z; exact superpose p86 p122
  have p124 : ∀ (x y z : G), ((((sq x) ◇ (sq y)) ◇ ((sq y) ◇ (sq z))) ◇ (sq y)) = (sq y) := by intro x y z; exact superpose p108 p6
  have p125 : ∀ (x y : G), (((sq (sq x)) ◇ ((sq x) ◇ (sq y))) ◇ (sq x)) = (sq x) := by intro x y; exact superpose p3 p124
  have p126 : ∀ (x y : G), (((sq x) ◇ ((sq x) ◇ (sq y))) ◇ (sq x)) = (sq x) := by intro x y; exact superpose p86 p125
  have p127 : ∀ (x y z : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ ((sq y) ◇ (sq z))) = (sq y) := by intro x y z; exact superpose p126 p93
  have p128 : ∀ (x y : G), (((sq (sq x)) ◇ (sq x)) ◇ ((sq x) ◇ (sq y))) = (sq x) := by intro x y; exact superpose p3 p127
  have p129 : ∀ (x y : G), (((sq x) ◇ (sq x)) ◇ ((sq x) ◇ (sq y))) = (sq x) := by intro x y; exact superpose p86 p128
  have p130 : ∀ (x y : G), ((sq (sq x)) ◇ ((sq x) ◇ (sq y))) = (sq x) := by intro x y; exact superpose p3 p129
  have p131 : ∀ (x y : G), ((sq x) ◇ ((sq x) ◇ (sq y))) = (sq x) := by intro x y; exact superpose p86 p130
  have p132 : ∀ (x y : G), (((sq (x ◇ (sq y))) ◇ ((sq y) ◇ x)) ◇ (x ◇ (sq y))) = (sq y) := by intro x y; exact superpose p131 p12
  have p133 : ∀ (x y z u : G), ((((sq x) ◇ (sq y)) ◇ (((sq y) ◇ (sq z)) ◇ ((sq u) ◇ ((sq ((sq z) ◇ (sq y))) ◇ (sq y))))) ◇ ((sq z) ◇ (sq y))) = ((sq y) ◇ (sq z)) := by intro x y z u; exact superpose p131 p17
  have p134 : ∀ (x y : G), (((sq (sq x)) ◇ (sq x)) ◇ ((sq x) ◇ ((sq y) ◇ (sq x)))) = (sq x) := by intro x y; exact superpose p3 p123
  have p135 : ∀ (x y : G), (((sq x) ◇ (sq x)) ◇ ((sq x) ◇ ((sq y) ◇ (sq x)))) = (sq x) := by intro x y; exact superpose p86 p134
  have p136 : ∀ (x y : G), ((sq (sq x)) ◇ ((sq x) ◇ ((sq y) ◇ (sq x)))) = (sq x) := by intro x y; exact superpose p3 p135
  have p137 : ∀ (x y : G), ((sq x) ◇ ((sq x) ◇ ((sq y) ◇ (sq x)))) = (sq x) := by intro x y; exact superpose p86 p136
  have p138 : ∀ (x : G), (((sq x) ◇ x) ◇ ((sq x) ◇ x)) = (sq x) := by intro x; exact superpose p112 p116
  have p139 : ∀ (x : G), (sq ((sq x) ◇ x)) = (sq x) := by intro x; exact superpose p3 p138
  have p140 : ∀ (x y : G), ((((sq x) ◇ ((sq y) ◇ y)) ◇ (y ◇ (sq y))) ◇ ((sq y) ◇ y)) = y := by intro x y; exact superpose p139 p12
  have p141 : ∀ (x : G), (sq ((sq x) ◇ ((sq x) ◇ x))) = (sq ((sq x) ◇ x)) := by intro x; exact superpose p139 p139
  have p142 : ∀ (x : G), (sq ((sq x) ◇ ((sq x) ◇ x))) = (sq x) := by intro x; exact superpose p139 p141
  have p143 : ∀ (x : G), (sq ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x)))) = (sq ((sq x) ◇ ((sq x) ◇ x))) := by intro x; exact superpose p142 p139
  have p144 : ∀ (x : G), (sq ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x)))) = (sq x) := by intro x; exact superpose p142 p143
  have p145 : ∀ (x y : G), ((sq x) ◇ ((sq ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x)))) ◇ (((sq y) ◇ ((sq ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x)))) ◇ ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))))) ◇ (sq ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))))))) = ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))) := by intro x y; exact superpose p144 p112
  have p146 : ∀ (x y : G), ((sq x) ◇ ((sq x) ◇ (((sq y) ◇ ((sq ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x)))) ◇ ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))))) ◇ (sq ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))))))) = ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))) := by intro x y; exact superpose p144 p145
  have p147 : ∀ (x y : G), ((sq x) ◇ ((sq x) ◇ (((sq y) ◇ ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))))) ◇ (sq ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))))))) = ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))) := by intro x y; exact superpose p144 p146
  have p148 : ∀ (x y : G), ((sq x) ◇ ((sq x) ◇ (((sq y) ◇ ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))))) ◇ (sq x)))) = ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))) := by intro x y; exact superpose p144 p147
  have p149 : ∀ (x : G), ((sq x) ◇ ((sq x) ◇ x)) = x := by intro x; exact superpose p132 p140
  have p150 : ∀ (x y : G), ((((sq x) ◇ ((sq y) ◇ ((sq y) ◇ y))) ◇ (((sq y) ◇ y) ◇ (sq ((sq y) ◇ y)))) ◇ ((sq ((sq y) ◇ y)) ◇ ((sq y) ◇ y))) = ((sq y) ◇ y) := by intro x y; exact superpose p139 p140
  have p151 : ∀ (x y : G), ((((sq x) ◇ y) ◇ (((sq y) ◇ y) ◇ (sq ((sq y) ◇ y)))) ◇ ((sq ((sq y) ◇ y)) ◇ ((sq y) ◇ y))) = ((sq y) ◇ y) := by intro x y; exact superpose p149 p150
  have p152 : ∀ (x y : G), ((((sq x) ◇ y) ◇ (((sq y) ◇ y) ◇ (sq y))) ◇ ((sq ((sq y) ◇ y)) ◇ ((sq y) ◇ y))) = ((sq y) ◇ y) := by intro x y; exact superpose p139 p151
  have p153 : ∀ (x y : G), ((((sq x) ◇ y) ◇ (((sq y) ◇ y) ◇ (sq y))) ◇ ((sq y) ◇ ((sq y) ◇ y))) = ((sq y) ◇ y) := by intro x y; exact superpose p139 p152
  have p154 : ∀ (x y : G), ((((sq x) ◇ y) ◇ (((sq y) ◇ y) ◇ (sq y))) ◇ y) = ((sq y) ◇ y) := by intro x y; exact superpose p149 p153
  have p155 : ∀ (x y : G), ((sq x) ◇ ((sq x) ◇ (((sq y) ◇ ((sq x) ◇ ((sq x) ◇ x))) ◇ (sq x)))) = ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))) := by intro x y; exact superpose p149 p148
  have p156 : ∀ (x y : G), ((sq x) ◇ ((sq x) ◇ (((sq y) ◇ x) ◇ (sq x)))) = ((sq x) ◇ ((sq x) ◇ ((sq x) ◇ x))) := by intro x y; exact superpose p149 p155
  have p157 : ∀ (x y : G), ((sq x) ◇ ((sq x) ◇ (((sq y) ◇ x) ◇ (sq x)))) = ((sq x) ◇ x) := by intro x y; exact superpose p149 p156
  have p158 : ∀ (x y : G), ((((sq x) ◇ (y ◇ y)) ◇ (sq y)) ◇ ((sq y) ◇ y)) = y := by intro x y; exact superpose p149 p11
  have p159 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ ((sq y) ◇ y)) = y := by intro x y; exact superpose p3 p158
  have p160 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ (sq ((sq y) ◇ y))) ◇ ((sq ((sq y) ◇ y)) ◇ ((sq y) ◇ y))) = ((sq y) ◇ y) := by intro x y; exact superpose p139 p159
  have p161 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ ((sq ((sq y) ◇ y)) ◇ ((sq y) ◇ y))) = ((sq y) ◇ y) := by intro x y; exact superpose p139 p160
  have p162 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ ((sq y) ◇ ((sq y) ◇ y))) = ((sq y) ◇ y) := by intro x y; exact superpose p139 p161
  have p163 : ∀ (x y : G), ((((sq x) ◇ (sq y)) ◇ (sq y)) ◇ y) = ((sq y) ◇ y) := by intro x y; exact superpose p149 p162
  have p164 : ∀ (x y : G), ((sq ((sq x) ◇ (sq y))) ◇ ((sq ((sq x) ◇ (sq y))) ◇ ((sq x) ◇ (sq ((sq x) ◇ (sq y)))))) = ((sq ((sq x) ◇ (sq y))) ◇ ((sq x) ◇ (sq y))) := by intro x y; exact superpose p131 p157
  have p165 : ∀ (x y : G), (sq ((sq x) ◇ (sq y))) = ((sq ((sq x) ◇ (sq y))) ◇ ((sq x) ◇ (sq y))) := by intro x y; exact superpose p137 p164
  have p166 : ∀ (x y : G), ((sq ((sq x) ◇ (sq y))) ◇ ((sq x) ◇ (sq y))) = (sq ((sq x) ◇ (sq y))) := by intro x y; symm; apply p165
  have p167 : ∀ (x y : G), (((sq x) ◇ (((sq ((sq x) ◇ (sq y))) ◇ ((sq x) ◇ (sq y))) ◇ (sq ((sq x) ◇ (sq y))))) ◇ ((sq x) ◇ (sq y))) = ((sq ((sq x) ◇ (sq y))) ◇ ((sq x) ◇ (sq y))) := by intro x y; exact superpose p131 p154
  have p168 : ∀ (x y : G), (((sq x) ◇ ((sq ((sq x) ◇ (sq y))) ◇ (sq ((sq x) ◇ (sq y))))) ◇ ((sq x) ◇ (sq y))) = ((sq ((sq x) ◇ (sq y))) ◇ ((sq x) ◇ (sq y))) := by intro x y; exact superpose p166 p167
  have p169 : ∀ (x y : G), (((sq x) ◇ (sq (sq ((sq x) ◇ (sq y))))) ◇ ((sq x) ◇ (sq y))) = ((sq ((sq x) ◇ (sq y))) ◇ ((sq x) ◇ (sq y))) := by intro x y; exact superpose p3 p168
  have p170 : ∀ (x y : G), (((sq x) ◇ (sq ((sq x) ◇ (sq y)))) ◇ ((sq x) ◇ (sq y))) = ((sq ((sq x) ◇ (sq y))) ◇ ((sq x) ◇ (sq y))) := by intro x y; exact superpose p86 p169
  have p171 : ∀ (x y : G), (((sq x) ◇ (sq ((sq x) ◇ (sq y)))) ◇ ((sq x) ◇ (sq y))) = (sq ((sq x) ◇ (sq y))) := by intro x y; exact superpose p166 p170
  have p172 : ∀ (x y z : G), ((((sq x) ◇ ((sq ((sq y) ◇ (sq z))) ◇ ((sq y) ◇ (sq z)))) ◇ (sq ((sq y) ◇ (sq z)))) ◇ ((sq y) ◇ (sq z))) = ((sq y) ◇ (sq z)) := by intro x y z; exact superpose p166 p11
  have p173 : ∀ (x y z : G), ((((sq x) ◇ (sq ((sq y) ◇ (sq z)))) ◇ (sq ((sq y) ◇ (sq z)))) ◇ ((sq y) ◇ (sq z))) = ((sq y) ◇ (sq z)) := by intro x y z; exact superpose p166 p172
  have p174 : ∀ (y z : G), ((sq ((sq y) ◇ (sq z))) ◇ ((sq y) ◇ (sq z))) = ((sq y) ◇ (sq z)) := by intro y z; exact superpose p163 p173
  have p175 : ∀ (x y : G), (sq ((sq x) ◇ (sq y))) = ((sq x) ◇ (sq y)) := by intro x y; exact superpose p166 p174
  have p176 : ∀ (x y : G), (((sq x) ◇ ((sq x) ◇ (sq y))) ◇ ((sq x) ◇ (sq y))) = (sq ((sq x) ◇ (sq y))) := by intro x y; exact superpose p175 p171
  have p177 : ∀ (x y : G), ((sq x) ◇ ((sq x) ◇ (sq y))) = (sq ((sq x) ◇ (sq y))) := by intro x y; exact superpose p131 p176
  have p178 : ∀ (x y : G), (sq x) = (sq ((sq x) ◇ (sq y))) := by intro x y; exact superpose p131 p177
  have p179 : ∀ (x y : G), (sq x) = ((sq x) ◇ (sq y)) := by intro x y; exact superpose p175 p178
  have p180 : ∀ (x y : G), ((sq x) ◇ (sq y)) = (sq x) := by intro x y; symm; apply p179
  have p181 : ∀ (x y z u : G), (((sq x) ◇ (((sq y) ◇ (sq z)) ◇ ((sq u) ◇ ((sq ((sq z) ◇ (sq y))) ◇ (sq y))))) ◇ ((sq z) ◇ (sq y))) = ((sq y) ◇ (sq z)) := by intro x y z u; exact superpose p180 p133
  have p182 : ∀ (x y u z : G), (((sq x) ◇ ((sq y) ◇ ((sq u) ◇ ((sq ((sq z) ◇ (sq y))) ◇ (sq y))))) ◇ ((sq z) ◇ (sq y))) = ((sq y) ◇ (sq z)) := by intro x y u z; exact superpose p180 p181
  have p183 : ∀ (x y u z : G), (((sq x) ◇ ((sq y) ◇ ((sq u) ◇ ((sq (sq z)) ◇ (sq y))))) ◇ ((sq z) ◇ (sq y))) = ((sq y) ◇ (sq z)) := by intro x y u z; exact superpose p180 p182
  have p184 : ∀ (x y u z : G), (((sq x) ◇ ((sq y) ◇ ((sq u) ◇ ((sq z) ◇ (sq y))))) ◇ ((sq z) ◇ (sq y))) = ((sq y) ◇ (sq z)) := by intro x y u z; exact superpose p86 p183
  have p185 : ∀ (x y u z : G), (((sq x) ◇ ((sq y) ◇ ((sq u) ◇ (sq z)))) ◇ ((sq z) ◇ (sq y))) = ((sq y) ◇ (sq z)) := by intro x y u z; exact superpose p180 p184
  have p186 : ∀ (x y u z : G), (((sq x) ◇ ((sq y) ◇ (sq u))) ◇ ((sq z) ◇ (sq y))) = ((sq y) ◇ (sq z)) := by intro x y u z; exact superpose p180 p185
  have p187 : ∀ (x y z : G), (((sq x) ◇ (sq y)) ◇ ((sq z) ◇ (sq y))) = ((sq y) ◇ (sq z)) := by intro x y z; exact superpose p180 p186
  have p188 : ∀ (x z y : G), ((sq x) ◇ ((sq z) ◇ (sq y))) = ((sq y) ◇ (sq z)) := by intro x z y; exact superpose p180 p187
  have p189 : ∀ (x z y : G), ((sq x) ◇ (sq z)) = ((sq y) ◇ (sq z)) := by intro x z y; exact superpose p180 p188
  have p190 : ∀ (x y z : G), (sq x) = ((sq y) ◇ (sq z)) := by intro x y z; exact superpose p180 p189
  have p191 : ∀ (x y : G), (sq x) = (sq y) := by intro x y; exact superpose p180 p190
  exact p191

theorem squares163869006 {G : Type*} [Magma G] (h : Equation163869006 G) : Equation40 G :=
  certificate163869006 h (fun x => x ◇ x) (fun _ => rfl)

end HNAllLaws.Middle

#print axioms HNAllLaws.Middle.squares163869006

namespace HNAllLaws

theorem Equation163869006_implies_Equation42323216 (G : Type*) [Magma G] (h : Equation163869006 G) : Equation42323216 G := by
  have h40 : Equation40 G := Middle.squares163869006 h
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
  have eq7 (X0 X1 X2 X3 : G) : ((((X1 ◇ X1) ◇ (((X2 ◇ X0) ◇ X3) ◇ X0)) ◇ (X0 ◇ X2)) ◇ X3) = X0 := mod_symm (h ..)
  have eq8 (X0 X1 : G) : (X1 ◇ X1) = (X0 ◇ X0) := mod_symm (h40 ..)
  have eq9 : sK0 ≠ (sK1 ◇ ((((sK1 ◇ sK1) ◇ sK0) ◇ sK2) ◇ (((sK1 ◇ sK1) ◇ sK1) ◇ sK2))) := mod_symm nh
  have eq10 : sKf3 = (sK1 ◇ sK1) := rfl -- local definition 10
  have eq11 : (sK1 ◇ sK1) = sKf3 := mod_symm (eq10 ..) -- reorient equations 10
  have eq12 : sKf4 = (sKf3 ◇ sK0) := rfl -- local definition 12
  have eq13 : (sKf3 ◇ sK0) = sKf4 := mod_symm (eq12 ..) -- reorient equations 12
  have eq14 : sKf5 = (sKf4 ◇ sK2) := rfl -- local definition 14
  have eq15 : (sKf4 ◇ sK2) = sKf5 := mod_symm (eq14 ..) -- reorient equations 14
  have eq16 : sKf6 = (sKf3 ◇ sK1) := rfl -- local definition 16
  have eq17 : (sKf3 ◇ sK1) = sKf6 := mod_symm (eq16 ..) -- reorient equations 16
  have eq18 : sKf7 = (sKf6 ◇ sK2) := rfl -- local definition 18
  have eq19 : (sKf6 ◇ sK2) = sKf7 := mod_symm (eq18 ..) -- reorient equations 18
  have eq20 : sKf8 = (sKf5 ◇ sKf7) := rfl -- local definition 20
  have eq21 : (sKf5 ◇ sKf7) = sKf8 := mod_symm (eq20 ..) -- reorient equations 20
  have eq22 : sKf9 = (sK1 ◇ sKf8) := rfl -- local definition 22
  have eq23 : (sK1 ◇ sKf8) = sKf9 := mod_symm (eq22 ..) -- reorient equations 22
  have eq24 : sK0 ≠ sKf9 := mod_symm eq9 -- definition folding 9,23,21,19,17,11,15,13,11
  have eq25 : sKf7 = ((sKf3 ◇ sK1) ◇ sK2) := superpose eq17 eq19 -- forward demodulation 19,17
  have eq33 (X0 : G) : (X0 ◇ X0) = sKf3 := superpose eq8 eq11 -- superposition 11,8
  have eq40 (X0 : G) : sKf7 = (((X0 ◇ X0) ◇ sK1) ◇ sK2) := superpose eq33 eq25 -- superposition 25,33
  have eq52 (X0 X1 X2 : G) : (((sKf3 ◇ (((X0 ◇ X1) ◇ X2) ◇ X1)) ◇ (X1 ◇ X0)) ◇ X2) = X1 := superpose eq11 eq7 -- superposition 7,11
  have eq72 (X0 : G) : sK2 = ((((X0 ◇ X0) ◇ sKf7) ◇ (sK2 ◇ sK2)) ◇ sK1) := superpose eq40 eq7 -- superposition 7,40
  have eq86 (X0 : G) : sK2 = ((((X0 ◇ X0) ◇ sKf7) ◇ sKf3) ◇ sK1) := superpose eq33 eq72 -- forward demodulation 72,33
  have eq90 : sK2 = (((sKf3 ◇ sKf7) ◇ sKf3) ◇ sK1) := superpose eq11 eq86 -- superposition 86,11
  have eq155 (X0 X1 : G) : (((sKf3 ◇ (sKf3 ◇ X1)) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X1 := superpose eq33 eq52 -- superposition 52,33
  have eq160 (X0 X1 : G) : (((sKf3 ◇ ((sKf3 ◇ X1) ◇ X0)) ◇ sKf3) ◇ X1) = X0 := superpose eq33 eq52 -- superposition 52,33
  have eq162 (X0 X1 X2 : G) : (((sKf3 ◇ (((X0 ◇ X0) ◇ X2) ◇ X1)) ◇ (X0 ◇ X0)) ◇ X2) = X1 := superpose eq8 eq52 -- superposition 52,8
  have eq188 (X0 : G) : (((sKf3 ◇ (sKf4 ◇ X0)) ◇ sKf3) ◇ sK0) = X0 := superpose eq13 eq160 -- superposition 160,13
  have eq189 (X0 : G) : (((sKf3 ◇ (sKf3 ◇ X0)) ◇ sKf3) ◇ sKf3) = X0 := superpose eq33 eq160 -- superposition 160,33
  have eq191 (X0 X1 : G) : (((sKf3 ◇ ((X0 ◇ X0) ◇ X1)) ◇ sKf3) ◇ sKf3) = X1 := superpose eq8 eq160 -- superposition 160,8
  have eq196 (X0 X1 : G) : (sKf3 ◇ X1) = (((sKf3 ◇ (X0 ◇ X0)) ◇ sKf3) ◇ X1) := superpose eq8 eq160 -- superposition 160,8
  have eq345 (X0 : G) : sKf3 = (sKf3 ◇ ((sKf3 ◇ (X0 ◇ X0)) ◇ sKf3)) := superpose eq196 eq33 -- superposition 33,196
  have eq383 (X0 : G) : sKf3 = ((sKf3 ◇ sKf3) ◇ (X0 ◇ X0)) := superpose eq345 eq160 -- superposition 160,345
  have eq395 (X0 : G) : sKf3 = (sKf3 ◇ (X0 ◇ X0)) := superpose eq33 eq383 -- forward demodulation 383,33
  have eq427 (X0 X1 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ (X1 ◇ X1)) := superpose eq33 eq395 -- superposition 395,33
  have eq437 (X0 X1 : G) : (((sKf3 ◇ (sKf3 ◇ X1)) ◇ sKf3) ◇ (X0 ◇ X0)) = X1 := superpose eq395 eq160 -- superposition 160,395
  have eq457 (X0 : G) : (X0 ◇ X0) = ((X0 ◇ X0) ◇ sKf3) := superpose eq11 eq427 -- superposition 427,11
  have eq465 (X0 X1 : G) : (((sKf3 ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) = X0 := superpose eq427 eq52 -- superposition 52,427
  have eq509 (X0 : G) : sKf3 = (((sKf3 ◇ ((X0 ◇ sKf3) ◇ (X0 ◇ sKf3))) ◇ (sKf3 ◇ X0)) ◇ (X0 ◇ sKf3)) := superpose eq457 eq52 -- superposition 52,457
  have eq510 (X0 X1 : G) : sKf3 = ((((X1 ◇ X1) ◇ ((X0 ◇ sKf3) ◇ (X0 ◇ sKf3))) ◇ (sKf3 ◇ X0)) ◇ (X0 ◇ sKf3)) := superpose eq457 eq7 -- superposition 7,457
  have eq513 (X0 : G) : (((sKf3 ◇ ((X0 ◇ X0) ◇ X0)) ◇ (X0 ◇ X0)) ◇ sKf3) = X0 := superpose eq457 eq52 -- superposition 52,457
  have eq524 (X0 X1 : G) : sKf3 = (((X1 ◇ X1) ◇ (sKf3 ◇ X0)) ◇ (X0 ◇ sKf3)) := superpose eq427 eq510 -- forward demodulation 510,427
  have eq525 (X0 : G) : sKf3 = ((sKf3 ◇ (sKf3 ◇ X0)) ◇ (X0 ◇ sKf3)) := superpose eq395 eq509 -- forward demodulation 509,395
  have eq560 (X0 : G) : (X0 ◇ sKf3) = (((sKf3 ◇ sKf3) ◇ sKf3) ◇ (sKf3 ◇ X0)) := superpose eq525 eq160 -- superposition 160,525
  have eq562 (X0 X1 : G) : (sKf3 ◇ X1) = ((((X0 ◇ X0) ◇ (sKf3 ◇ (sKf3 ◇ X1))) ◇ ((sKf3 ◇ X1) ◇ sKf3)) ◇ (X1 ◇ sKf3)) := superpose eq525 eq7 -- superposition 7,525
  have eq567 (X1 : G) : (sKf3 ◇ X1) = (sKf3 ◇ (X1 ◇ sKf3)) := superpose eq524 eq562 -- forward demodulation 562,524
  have eq569 (X0 : G) : (X0 ◇ sKf3) = ((sKf3 ◇ sKf3) ◇ (sKf3 ◇ X0)) := superpose eq457 eq560 -- forward demodulation 560,457
  have eq609 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = (X0 ◇ sKf3) := superpose eq33 eq569 -- forward demodulation 569,33
  have eq641 (X0 X1 : G) : (((X1 ◇ sKf3) ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X1 := superpose eq609 eq155 -- backward demodulation 155,609
  have eq642 (X0 : G) : (((X0 ◇ sKf3) ◇ sKf3) ◇ sKf3) = X0 := superpose eq609 eq189 -- backward demodulation 189,609
  have eq644 (X0 X1 : G) : (((X1 ◇ sKf3) ◇ sKf3) ◇ (X0 ◇ X0)) = X1 := superpose eq609 eq437 -- backward demodulation 437,609
  have eq814 (X0 X1 : G) : ((sKf3 ◇ (((X1 ◇ X0) ◇ sKf3) ◇ X0)) ◇ (X0 ◇ X1)) = ((X0 ◇ sKf3) ◇ sKf3) := superpose eq52 eq642 -- superposition 642,52
  have eq817 (X0 X1 : G) : (X0 ◇ sKf3) = (sKf3 ◇ ((X1 ◇ X1) ◇ X0)) := superpose eq191 eq642 -- superposition 642,191
  have eq854 (X0 : G) : (((X0 ◇ sKf3) ◇ (X0 ◇ X0)) ◇ sKf3) = X0 := superpose eq817 eq513 -- backward demodulation 513,817
  have eq855 (X0 X1 : G) : (((X0 ◇ sKf3) ◇ (X0 ◇ X0)) ◇ (X1 ◇ X1)) = X0 := superpose eq817 eq465 -- backward demodulation 465,817
  have eq958 (X0 : G) : (sKf3 ◇ X0) = (sKf3 ◇ ((sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0)) ◇ sKf3)) := superpose eq160 eq567 -- superposition 567,160
  have eq979 (X0 : G) : (sKf3 ◇ X0) = (sKf3 ◇ (sKf3 ◇ ((sKf3 ◇ sKf3) ◇ X0))) := superpose eq567 eq958 -- forward demodulation 958,567
  have eq986 (X0 : G) : (sKf3 ◇ X0) = (((sKf3 ◇ sKf3) ◇ X0) ◇ sKf3) := superpose eq609 eq979 -- forward demodulation 979,609
  have eq987 (X0 : G) : (sKf3 ◇ X0) = ((sKf3 ◇ X0) ◇ sKf3) := superpose eq33 eq986 -- forward demodulation 986,33
  have eq994 (X0 X1 : G) : ((sKf3 ◇ ((sKf3 ◇ X1) ◇ X0)) ◇ X1) = X0 := superpose eq987 eq160 -- backward demodulation 160,987
  have eq1002 (X0 : G) : ((sKf3 ◇ (sKf4 ◇ X0)) ◇ sK0) = X0 := superpose eq987 eq188 -- backward demodulation 188,987
  have eq1013 : sK2 = ((sKf3 ◇ sKf7) ◇ sK1) := superpose eq987 eq90 -- backward demodulation 90,987
  have eq1023 (X0 : G) : sK2 = (((X0 ◇ X0) ◇ sKf7) ◇ sK1) := superpose eq33 eq1013 -- superposition 1013,33
  have eq1118 : sK1 = (((sKf3 ◇ sK2) ◇ (sK1 ◇ sK1)) ◇ sKf7) := superpose eq1023 eq52 -- superposition 52,1023
  have eq1127 : sK1 = (((sKf3 ◇ sK2) ◇ sKf3) ◇ sKf7) := superpose eq11 eq1118 -- forward demodulation 1118,11
  have eq1128 : sK1 = ((sKf3 ◇ sK2) ◇ sKf7) := superpose eq987 eq1127 -- forward demodulation 1127,987
  have eq1174 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = ((X0 ◇ sKf3) ◇ sKf3) := superpose eq567 eq609 -- superposition 609,567
  have eq1194 (X0 : G) : (X0 ◇ sKf3) = ((X0 ◇ sKf3) ◇ sKf3) := superpose eq609 eq1174 -- forward demodulation 1174,609
  have eq1199 (X0 X1 : G) : ((X1 ◇ sKf3) ◇ (X0 ◇ X0)) = X1 := superpose eq1194 eq644 -- backward demodulation 644,1194
  have eq1203 (X0 X1 : G) : (X0 ◇ sKf3) = ((sKf3 ◇ (((X1 ◇ X0) ◇ sKf3) ◇ X0)) ◇ (X0 ◇ X1)) := superpose eq1194 eq814 -- backward demodulation 814,1194
  have eq1223 (X0 : G) : (X0 ◇ sKf3) = X0 := superpose eq1199 eq854 -- backward demodulation 854,1199
  have eq1224 (X0 X1 : G) : (X0 ◇ (X1 ◇ X1)) = X0 := superpose eq1199 eq855 -- backward demodulation 855,1199
  have eq1257 (X0 X1 X2 : G) : ((sKf3 ◇ (((X0 ◇ X0) ◇ X2) ◇ X1)) ◇ X2) = X1 := superpose eq1224 eq162 -- backward demodulation 162,1224
  have eq1287 (X0 : G) : (sKf3 ◇ (sKf3 ◇ X0)) = X0 := superpose eq1223 eq609 -- backward demodulation 609,1223
  have eq1288 (X0 X1 : G) : ((X1 ◇ (X1 ◇ X0)) ◇ (X0 ◇ X1)) = X1 := superpose eq1223 eq641 -- backward demodulation 641,1223
  have eq1293 (X0 X1 : G) : (sKf3 ◇ ((X1 ◇ X1) ◇ X0)) = X0 := superpose eq1223 eq817 -- backward demodulation 817,1223
  have eq1303 (X0 X1 : G) : ((sKf3 ◇ (((X1 ◇ X0) ◇ sKf3) ◇ X0)) ◇ (X0 ◇ X1)) = X0 := superpose eq1223 eq1203 -- backward demodulation 1203,1223
  have eq1387 (X0 X1 : G) : ((sKf3 ◇ ((X1 ◇ X0) ◇ X0)) ◇ (X0 ◇ X1)) = X0 := superpose eq1223 eq1303 -- forward demodulation 1303,1223
  have eq1578 (X0 X1 : G) : ((X1 ◇ X1) ◇ X0) = (sKf3 ◇ X0) := superpose eq1293 eq1287 -- superposition 1287,1293
  have eq1660 (X0 X1 : G) : ((X0 ◇ X0) ◇ (sKf3 ◇ X1)) = X1 := superpose eq1578 eq1287 -- superposition 1287,1578
  have eq1790 (X0 X1 : G) : (((sKf3 ◇ (X0 ◇ X1)) ◇ (X1 ◇ X1)) ◇ (sKf3 ◇ X0)) = X1 := superpose eq1660 eq52 -- superposition 52,1660
  have eq1816 (X0 X1 : G) : ((sKf3 ◇ (X0 ◇ X1)) ◇ (sKf3 ◇ X0)) = X1 := superpose eq1224 eq1790 -- forward demodulation 1790,1224
  have eq1841 (X0 X1 : G) : ((sKf3 ◇ X0) ◇ ((sKf3 ◇ X1) ◇ X0)) = X1 := superpose eq994 eq994 -- superposition 994,994
  have eq1845 (X0 : G) : sK0 = ((sKf3 ◇ X0) ◇ (sKf4 ◇ X0)) := superpose eq1002 eq994 -- superposition 994,1002
  have eq1891 (X0 X1 : G) : sK0 = (X0 ◇ (sKf4 ◇ ((X1 ◇ X1) ◇ X0))) := superpose eq1293 eq1845 -- superposition 1845,1293
  have eq2275 : sKf5 = ((sKf5 ◇ sKf8) ◇ (sKf7 ◇ sKf5)) := superpose eq21 eq1288 -- superposition 1288,21
  have eq2442 (X0 X1 : G) : (sKf3 ◇ X0) = ((sKf3 ◇ X1) ◇ (X0 ◇ X1)) := superpose eq1287 eq1841 -- superposition 1841,1287
  have eq3140 (X0 X1 X2 : G) : (((sKf3 ◇ ((((sKf4 ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1) ◇ X2) ◇ X1)) ◇ sK0) ◇ X2) = X1 := superpose eq1891 eq52 -- superposition 52,1891
  have eq4903 : (sKf7 ◇ sKf5) = ((sKf3 ◇ sKf5) ◇ (sKf3 ◇ (sKf5 ◇ sKf8))) := superpose eq2275 eq1816 -- superposition 1816,2275
  have eq8336 (X0 X1 : G) : (X0 ◇ X1) = ((sKf3 ◇ X0) ◇ ((X1 ◇ X0) ◇ X0)) := superpose eq1387 eq994 -- superposition 994,1387
  have eq8357 (X0 X1 : G) : (X0 ◇ X1) = (sKf3 ◇ (X1 ◇ X0)) := superpose eq2442 eq8336 -- forward demodulation 8336,2442
  have eq8643 (X0 X1 X2 : G) : ((X1 ◇ ((X0 ◇ X0) ◇ X2)) ◇ X2) = X1 := superpose eq8357 eq1257 -- backward demodulation 1257,8357
  have eq8689 (X0 X1 X2 : G) : (((X1 ◇ (((sKf4 ◇ ((X0 ◇ X0) ◇ X1)) ◇ X1) ◇ X2)) ◇ sK0) ◇ X2) = X1 := superpose eq8357 eq3140 -- backward demodulation 3140,8357
  have eq8785 (X0 X1 : G) : ((X0 ◇ (sKf3 ◇ X1)) ◇ X1) = X0 := superpose eq8357 eq994 -- backward demodulation 994,8357
  have eq8942 : (sKf7 ◇ sKf5) = ((sKf3 ◇ sKf5) ◇ (sKf8 ◇ sKf5)) := superpose eq8357 eq4903 -- backward demodulation 4903,8357
  have eq9120 : (sKf7 ◇ sKf5) = (sKf3 ◇ sKf8) := superpose eq2442 eq8942 -- forward demodulation 8942,2442
  have eq9303 (X1 X2 : G) : (((X1 ◇ (sKf4 ◇ X2)) ◇ sK0) ◇ X2) = X1 := superpose eq8643 eq8689 -- backward demodulation 8689,8643
  have eq12284 (X0 : G) : (((X0 ◇ sKf5) ◇ sK0) ◇ sK2) = X0 := superpose eq15 eq9303 -- superposition 9303,15
  have eq12437 : sKf7 = (((sKf3 ◇ sKf8) ◇ sK0) ◇ sK2) := superpose eq9120 eq12284 -- superposition 12284,9120
  have eq12517 : ((sKf3 ◇ sK2) ◇ sKf7) = (sKf3 ◇ ((sKf3 ◇ sKf8) ◇ sK0)) := superpose eq12437 eq2442 -- superposition 2442,12437
  have eq12526 : ((sKf3 ◇ sK2) ◇ sKf7) = (sK0 ◇ (sKf3 ◇ sKf8)) := superpose eq8357 eq12517 -- forward demodulation 12517,8357
  have eq12528 : sK1 = (sK0 ◇ (sKf3 ◇ sKf8)) := superpose eq1128 eq12526 -- forward demodulation 12526,1128
  have eq12532 : sK0 = (sK1 ◇ sKf8) := superpose eq12528 eq8785 -- superposition 8785,12528
  have eq12544 : sK0 = sKf9 := superpose eq23 eq12532 -- forward demodulation 12532,23
  subsumption eq12544 eq24

end HNAllLaws

#print axioms HNAllLaws.Equation163869006_implies_Equation42323216
