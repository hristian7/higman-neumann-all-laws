import equational_theories.HNAllLaws.Middle
import equational_theories.HNAllLaws.Ward
import Mathlib.Algebra.Group.MinimalAxioms

namespace HNAllLaws.Middle

variable {G : Type*} [Magma G]

/-- Simultaneous right translations preserve the binary product up to a change of base.
Their resulting permutations form the right regular action of a group on the carrier. -/
theorem groupIsotopeOfPairInvariant (o : G)
    (left : ∀ a : G, Function.Bijective (fun x : G => a ◇ x))
    (right : ∀ a : G, Function.Bijective (fun x : G => x ◇ a))
    (pair : ∀ a b z w : G, (a ◇ z) ◇ (b ◇ z) = (a ◇ w) ◇ (b ◇ w)) :
    ∃ gr : Group G, ∃ f g : G ≃ G, letI := gr; ∀ x y, x ◇ y = f x * g y := by
  let R (a : G) : G ≃ G := Equiv.ofBijective (fun x => x ◇ a) (right a)
  let σ (a : G) := (R o).symm.trans (R a)
  let Preserves (f : G ≃ G) := ∀ x y : G, f x ◇ f y = x ◇ y
  have preserve (a : G) : Preserves (σ a) := by
    intro x y
    have q := pair ((R o).symm x) ((R o).symm y) a o
    change σ a x ◇ σ a y = R o ((R o).symm x) ◇ R o ((R o).symm y) at q
    simpa only [Equiv.apply_symm_apply] using q
  have unique (f g : G ≃ G) (hf : Preserves f) (hg : Preserves g) (ho : f o = g o) :
      f = g := by
    ext x
    apply (left (f o)).1
    calc
      f o ◇ f x = o ◇ x := hf o x
      _ = g o ◇ g x := (hg o x).symm
      _ = f o ◇ g x := by rw [ho]
  let label : G ≃ G :=
    Equiv.ofBijective (fun a => (R o).symm o ◇ a) (left ((R o).symm o))
  let T (b : G) := σ (label.symm b)
  have atBase (b : G) : T b o = b := label.apply_symm_apply b
  have comp (y z : G) : (T y).trans (T z) = T (T z y) := by
    apply unique
    · intro a b
      change T z (T y a) ◇ T z (T y b) = a ◇ b
      exact (preserve _ _ _).trans (preserve _ _ _)
    · exact preserve _
    · change T z (T y o) = T (T z y) o
      rw [atBase, atBase]
  letI : Mul G := ⟨fun a b => T b a⟩
  letI : One G := ⟨o⟩
  letI : Inv G := ⟨fun a => (T a).symm o⟩
  let gr : Group G := Group.ofLeftAxioms
    (fun a b c => DFunLike.congr_fun (comp b c) a)
    atBase
    (fun a => (T a).apply_symm_apply o)
  refine ⟨gr, R o, label, ?_⟩
  intro x y
  change x ◇ y = R (label.symm (label y)) ((R o).symm (R o x))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

private theorem eqOfPairIsSquare (o : G)
    (square : ∀ a : G, a ◇ a = o)
    (pair : ∀ a b z w : G, (a ◇ z) ◇ (b ◇ z) = (a ◇ w) ◇ (b ◇ w))
    (right : ∀ a : G, Function.Injective (fun x : G => x ◇ a))
    {a b z : G} (h : (a ◇ z) ◇ (b ◇ z) = o) : a = b := by
  have q := (pair a b b z).trans h
  rw [square b] at q
  have p := right o (q.trans (square o).symm)
  exact right b (p.trans (square b).symm)

private theorem pairSquaresCompare (o : G) (square : ∀ a : G, a ◇ a = o)
    (pair : ∀ a b z w : G, (a ◇ z) ◇ (b ◇ z) = (a ◇ w) ◇ (b ◇ w))
    (a : G) : (a ◇ o) ◇ o = o ◇ (o ◇ a) := by
  simpa only [square a, square o] using pair a o o a

private theorem hnOfPairedUnit (o : G) (unit : ∀ a : G, a ◇ o = a)
    (square : ∀ a : G, a ◇ a = o)
    (pair : ∀ a b z w : G, (a ◇ z) ◇ (b ◇ z) = (a ◇ w) ◇ (b ◇ w)) :
    Equation42323216 G := by
  have ward : Ward G := ⟨o, unit, square, fun a b z => by
    simpa only [unit] using pair a b z o⟩
  intro x y z
  normalize_ward ward

theorem hnOf90206751OfBijective (h : Equation90206751 G)
    (left : ∀ a : G, Function.Bijective (fun x : G => a ◇ x))
    (right : ∀ a : G, Function.Bijective (fun x : G => x ◇ a)) :
    Equation42323216 G := by
  let A (x y : G) := y ◇ x
  let B (x y : G) := (((x ◇ x) ◇ x) ◇ (x ◇ y))
  have pair := pairInvariantOfLeftParameter A B h
    (fun x => (right x).2) (fun x => (left x).1) (fun x => (right x).1)
  have same := squaresOfPairInvariant pair (fun x => (left x).2)
  intro x y z
  let o := y ◇ y
  have sq (a : G) : a ◇ a = o := same a y
  have unit (a : G) : a ◇ o = a := by
    have q := (h o a o).symm
    simp only [sq o] at q
    have p := eqOfPairIsSquare o sq pair (fun t => (right t).1) q
    rw [← pairSquaresCompare o sq pair] at p
    exact ((right o).1 p).symm
  exact hnOfPairedUnit o unit sq pair x y z

theorem hnOf90209038OfBijective (h : Equation90209038 G)
    (left : ∀ a : G, Function.Bijective (fun x : G => a ◇ x))
    (right : ∀ a : G, Function.Bijective (fun x : G => x ◇ a)) :
    Equation42323216 G := by
  let A (x y : G) := y ◇ x
  let B (x y : G) := (((y ◇ y) ◇ x) ◇ (x ◇ y))
  have pair := pairInvariantOfLeftParameter A B h
    (fun x => (right x).2) (fun x => (left x).1) (fun x => (right x).1)
  have same := squaresOfPairInvariant pair (fun x => (left x).2)
  intro x y z
  let o := y ◇ y
  have sq (a : G) : a ◇ a = o := same a y
  have unit (a : G) : a ◇ o = a := by
    have q := (h o a o).symm
    rw [sq a, sq o] at q
    have p := eqOfPairIsSquare o sq pair (fun t => (right t).1) q
    rw [← pairSquaresCompare o sq pair] at p
    exact ((right o).1 p).symm
  exact hnOfPairedUnit o unit sq pair x y z

theorem hnOf90214894OfBijective (h : Equation90214894 G)
    (left : ∀ a : G, Function.Bijective (fun x : G => a ◇ x))
    (right : ∀ a : G, Function.Bijective (fun x : G => x ◇ a)) :
    Equation42323216 G :=
  hnOf90206751OfBijective (fun x y z => h x y z x) left right

theorem hnOf105877422OfBijective (h : Equation105877422 G)
    (left : ∀ a : G, Function.Bijective (fun x : G => a ◇ x))
    (right : ∀ a : G, Function.Bijective (fun x : G => x ◇ a)) :
    Equation42323216 G := by
  let A (x y : G) := (y ◇ y) ◇ (y ◇ x)
  let B (x y : G) := (x ◇ x) ◇ y
  have pair := pairInvariantOfRightParameter A B h
    (fun x => (left (x ◇ x)).2) (fun x => (right x).1)
  have same := squaresOfPairInvariant pair (fun x => (left x).2)
  intro x y z
  let o := y ◇ y
  have sq (a : G) : a ◇ a = o := same a y
  have unit (a : G) : a ◇ o = a := by
    have q := (h o a o).symm
    rw [sq a, sq o] at q
    exact (left o).1 (eqOfPairIsSquare o sq pair (fun t => (right t).1) q)
  exact hnOfPairedUnit o unit sq pair x y z

theorem hnOf105881506OfBijective (h : Equation105881506 G)
    (left : ∀ a : G, Function.Bijective (fun x : G => a ◇ x))
    (right : ∀ a : G, Function.Bijective (fun x : G => x ◇ a)) :
    Equation42323216 G :=
  hnOf105877422OfBijective (fun x y z => h x y y z) left right

theorem hnOf73285871OfBijective (h : Equation73285871 G)
    (left : ∀ a : G, Function.Bijective (fun x : G => a ◇ x))
    (right : ∀ a : G, Function.Bijective (fun x : G => x ◇ a)) :
    Equation42323216 G := by
  intro x y z
  let o := y ◇ y
  obtain ⟨b, hb⟩ := (left y).2 y
  have sq (a : G) : a ◇ a = o := by
    obtain ⟨u, hu⟩ := (left (b ◇ y)).2 a
    obtain ⟨v, hv⟩ := (left (b ◇ y)).2 y
    have q := (left o).1 ((h b y u).symm.trans (h b y v))
    simpa only [hb, hu, hv, o] using q
  let A (a b : G) := (o ◇ a) ◇ b
  let B (a b : G) := (o ◇ a) ◇ (b ◇ (o ◇ a))
  have stripped (a b c : G) : a = (A a b ◇ c) ◇ (B a b ◇ c) := by
    apply (left o).1
    simpa only [sq b] using h (o ◇ a) b c
  have pair := pairInvariantOfLeftParameter A B stripped
    (fun a => (left (o ◇ a)).2) (fun a => (left a).1) (fun a => (right a).1)
  have unit (a : G) : a ◇ o = a := by
    have q := (stripped o a o).symm
    change (((o ◇ o) ◇ a) ◇ o) ◇ (((o ◇ o) ◇ (a ◇ (o ◇ o))) ◇ o) = o at q
    rw [sq o] at q
    exact ((left o).1 (eqOfPairIsSquare o sq pair (fun t => (right t).1) q)).symm
  exact hnOfPairedUnit o unit sq pair x y z

theorem hnOf73288447OfBijective (h : Equation73288447 G) (same : Equation40 G)
    (left : ∀ a : G, Function.Bijective (fun x : G => a ◇ x))
    (right : ∀ a : G, Function.Bijective (fun x : G => x ◇ a)) :
    Equation42323216 G := by
  intro x y z
  let o := y ◇ y
  have sq (a : G) : a ◇ a = o := same a y
  let A (a b : G) := b ◇ (o ◇ a)
  let B (a b : G) := (o ◇ a) ◇ ((o ◇ a) ◇ b)
  have stripped (a b c : G) : a = (A a b ◇ c) ◇ (B a b ◇ c) := by
    apply (left o).1
    simpa only [sq b] using h (o ◇ a) b c
  have pair := pairInvariantOfLeftParameter A B stripped
    (fun a => (right (o ◇ a)).2) (fun a => (left a).1) (fun a => (right a).1)
  have unit (a : G) : a ◇ o = a := by
    have q := (stripped o a o).symm
    change ((a ◇ (o ◇ o)) ◇ o) ◇ (((o ◇ o) ◇ ((o ◇ o) ◇ a)) ◇ o) = o at q
    rw [sq o] at q
    have p := eqOfPairIsSquare o sq pair (fun t => (right t).1) q
    rw [← pairSquaresCompare o sq pair] at p
    exact ((right o).1 p).symm
  exact hnOfPairedUnit o unit sq pair x y z


private theorem diagonalTranslationMaps [Finite G] (o : G) (outer K : G → G)
    (diag : ∀ a z : G, a = outer ((o ◇ z) ◇ (K a ◇ z)))
    (outerInj : Function.Injective outer)
    (baseOnto : Function.Surjective (fun z : G => o ◇ z)) :
    (∀ a : G, Function.Bijective (fun z : G => a ◇ z)) ∧
    (∀ a : G, Function.Bijective (fun z : G => z ◇ a)) := by
  have kinj : Function.Injective K := by
    intro a b eq
    exact (diag a o).trans
      ((congrArg (fun k => outer ((o ◇ o) ◇ (k ◇ o))) eq).trans (diag b o).symm)
  have konto := Finite.injective_iff_surjective.mp kinj
  constructor
  · intro a
    obtain ⟨z, rfl⟩ := baseOnto a
    have onto : Function.Surjective (fun t : G => (o ◇ z) ◇ t) := by
      intro t
      exact ⟨K (outer t) ◇ z, outerInj (diag (outer t) z).symm⟩
    exact ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  · intro z
    have inj : Function.Injective (fun t : G => t ◇ z) := by
      intro a b eq
      obtain ⟨u, rfl⟩ := konto a
      obtain ⟨v, rfl⟩ := konto b
      exact congrArg K ((diag u z).trans
        ((congrArg (fun r => outer ((o ◇ z) ◇ r)) eq).trans (diag v z).symm))
    exact ⟨inj, Finite.injective_iff_surjective.mp inj⟩

private theorem leftBaseOntoOfDiagonal [Finite G] (o : G) (K : G → G)
    (diag : ∀ x z : G, x = (o ◇ z) ◇ (K (o ◇ x) ◇ z)) :
    Function.Surjective (fun x : G => o ◇ x) := by
  apply Finite.injective_iff_surjective.mp
  intro a b eq
  exact (diag a o).trans
    ((congrArg (fun t => (o ◇ o) ◇ (K t ◇ o)) eq).trans (diag b o).symm)

private theorem diagonalSquareRow [Finite G] (o : G)
    (diag : ∀ x z : G, x = o ◇ ((o ◇ z) ◇ ((x ◇ o) ◇ z))) :
    (∀ a : G, Function.Bijective (fun z : G => a ◇ z)) ∧
    (∀ a : G, Function.Bijective (fun z : G => z ◇ a)) := by
  have onto : Function.Surjective (fun t : G => o ◇ t) := fun t => ⟨_, (diag t o).symm⟩
  exact diagonalTranslationMaps o (fun t => o ◇ t) (fun t => t ◇ o) diag
    (Finite.injective_iff_surjective.mpr onto) onto

theorem hnOf73285871OfSquares [Finite G] (h : Equation73285871 G) (same : Equation40 G) :
    Equation42323216 G := by
  intro x y z
  let o := y ◇ y
  have sq (a : G) : a ◇ a = o := same a y
  have diag (a c : G) : a = o ◇ ((o ◇ c) ◇ ((a ◇ o) ◇ c)) := by
    simpa only [sq a] using h a a c
  obtain ⟨left, right⟩ := diagonalSquareRow o diag
  exact hnOf73285871OfBijective h left right x y z

theorem hnOf73288447OfSquares [Finite G] (h : Equation73288447 G) (same : Equation40 G) :
    Equation42323216 G := by
  intro x y z
  let o := y ◇ y
  have sq (a : G) : a ◇ a = o := same a y
  have diag (a c : G) : a = o ◇ ((o ◇ c) ◇ ((a ◇ o) ◇ c)) := by
    simpa only [sq a] using h a a c
  obtain ⟨left, right⟩ := diagonalSquareRow o diag
  exact hnOf73288447OfBijective h same left right x y z

theorem hnOf90206751OfSquares [Finite G] (h : Equation90206751 G) (same : Equation40 G) :
    Equation42323216 G := by
  intro x y z
  let o := y ◇ y
  have sq (a : G) : a ◇ a = o := same a y
  have diag (a c : G) : a = (o ◇ c) ◇ (((o ◇ a) ◇ o) ◇ c) := by
    simpa only [sq a] using h a a c
  obtain ⟨left, right⟩ := diagonalTranslationMaps o id _ diag (by intro a b eq; exact eq)
    (leftBaseOntoOfDiagonal o (fun t => t ◇ o) diag)
  exact hnOf90206751OfBijective h left right x y z

theorem hnOf90209038OfSquares [Finite G] (h : Equation90209038 G) (same : Equation40 G) :
    Equation42323216 G := by
  intro x y z
  let o := y ◇ y
  have sq (a : G) : a ◇ a = o := same a y
  have diag (a c : G) : a = (o ◇ c) ◇ (((o ◇ a) ◇ o) ◇ c) := by
    simpa only [sq a] using h a a c
  obtain ⟨left, right⟩ := diagonalTranslationMaps o id _ diag (by intro a b eq; exact eq)
    (leftBaseOntoOfDiagonal o (fun t => t ◇ o) diag)
  exact hnOf90209038OfBijective h left right x y z

theorem hnOf90214894OfSquares [Finite G] (h : Equation90214894 G) (same : Equation40 G) :
    Equation42323216 G :=
  hnOf90206751OfSquares (fun x y z => h x y z x) same

theorem hnOf105877422OfSquares [Finite G] (h : Equation105877422 G) (same : Equation40 G) :
    Equation42323216 G := by
  intro x y z
  let o := y ◇ y
  have sq (a : G) : a ◇ a = o := same a y
  have diag (a c : G) : a = (o ◇ c) ◇ ((o ◇ a) ◇ c) := by
    simpa only [sq a, sq o] using h a a c
  obtain ⟨left, right⟩ := diagonalTranslationMaps o id _ diag (by intro a b eq; exact eq)
    (leftBaseOntoOfDiagonal o id diag)
  exact hnOf105877422OfBijective h left right x y z

end HNAllLaws.Middle

#print axioms HNAllLaws.Middle.groupIsotopeOfPairInvariant
#print axioms HNAllLaws.Middle.hnOf90206751OfBijective
#print axioms HNAllLaws.Middle.hnOf90209038OfBijective
#print axioms HNAllLaws.Middle.hnOf90214894OfBijective
#print axioms HNAllLaws.Middle.hnOf105877422OfBijective
#print axioms HNAllLaws.Middle.hnOf105881506OfBijective
#print axioms HNAllLaws.Middle.hnOf73285871OfBijective
#print axioms HNAllLaws.Middle.hnOf73288447OfBijective
#print axioms HNAllLaws.Middle.hnOf73285871OfSquares
#print axioms HNAllLaws.Middle.hnOf73288447OfSquares
#print axioms HNAllLaws.Middle.hnOf90206751OfSquares
#print axioms HNAllLaws.Middle.hnOf90209038OfSquares
#print axioms HNAllLaws.Middle.hnOf90214894OfSquares
#print axioms HNAllLaws.Middle.hnOf105877422OfSquares
