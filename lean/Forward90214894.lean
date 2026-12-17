import equational_theories.HNAllLaws.Forward90209038

namespace HNAllLaws

theorem Equation90214894_implies_Equation42323216 (G : Type*) [Magma G] [Finite G]
    (h : Equation90214894 G) : Equation42323216 G :=
  Equation90209038_implies_Equation42323216 G (fun x y z => h x y z y)

end HNAllLaws

#print axioms HNAllLaws.Equation90214894_implies_Equation42323216
