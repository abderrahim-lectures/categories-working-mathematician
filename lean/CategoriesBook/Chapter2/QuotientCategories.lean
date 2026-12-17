import Mathlib.CategoryTheory.Quotient

/-!
# Categories for the Working Mathematician — Chapter II, Lean companion

Quotient categories: congruences on hom-sets, the quotient category, the
quotient functor, and the universal functor induced on the quotient.
Each declaration matches a `lean` tag in the LaTeX chapter.
-/

namespace CategoriesBook.Ch2

universe u v

open CategoryTheory Opposite

/-! ## 8. Quotient Categories -/

-- Lean definition: congruence.
/-- A relation on hom-sets is a congruence when it is an equivalence preserved
by composition. -/
def isCongruence
    {C : Type u}
    [Category.{v} C]
    (r : HomRel C) :
    Prop :=
  CategoryTheory.Congruence r

-- Lean proof of Proposition 2.49 (quotient category).
/-- The quotient category of `C` by a relation `r` on each hom-set. -/
abbrev quotientCategory
    {C : Type u}
    [Category.{v} C]
    (r : HomRel C) :=
  CategoryTheory.Quotient r

-- Lean proof of Proposition 2.49 (quotient category).
/-- The universal functor `Q_R : C ⥤ C/R`. -/
def quotientFunctor
    {C : Type u}
    [Category.{v} C]
    (r : HomRel C) :
    C ⥤ quotientCategory r :=
  CategoryTheory.Quotient.functor r

-- Lean proof of Proposition 2.49 (quotient category).
/-- The quotient functor is a bijection on objects. -/
theorem quotientFunctor_obj_bijective
    {C : Type u}
    [Category.{v} C]
    (r : HomRel C) :
    Function.Bijective (quotientFunctor r).obj := by
  -- Injectivity: recover the object from its quotient image.
  constructor
  · intro a b h
    exact congrArg CategoryTheory.Quotient.as h
  -- Surjectivity: each object is the image of itself.
  · intro y
    cases y with
    | mk a =>
      -- The object `y` is the image of `a`.
      exact ⟨a, rfl⟩

-- Lean proof of Proposition 2.49 (quotient category).
/-- The quotient functor identifies related arrows. -/
theorem quotientFunctor_sound
    {C : Type u}
    [Category.{v} C]
    (r : HomRel C)
    {a b : C}
    {f f' : a ⟶ b}
    (h : r f f') :
    (quotientFunctor r).map f = (quotientFunctor r).map f' :=
  CategoryTheory.Quotient.sound r h

-- Lean proof of Proposition 2.49 (quotient category).
/-- The functor on the quotient induced by a functor that respects the
relation. -/
def quotientLift
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    (r : HomRel C)
    (F : C ⥤ D)
    (H : ∀ (x y : C) (f₁ f₂ : x ⟶ y), r f₁ f₂ → F.map f₁ = F.map f₂) :
    quotientCategory r ⥤ D :=
  CategoryTheory.Quotient.lift r F H

-- Lean proof of Proposition 2.49 (quotient category).
/-- The induced functor satisfies `H' ∘ Q_R = H`. -/
theorem quotientLift_spec
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    (r : HomRel C)
    (F : C ⥤ D)
    (H : ∀ (x y : C) (f₁ f₂ : x ⟶ y), r f₁ f₂ → F.map f₁ = F.map f₂) :
    quotientFunctor r ⋙ quotientLift r F H = F :=
  CategoryTheory.Quotient.lift_spec r F H

-- Lean proof of Proposition 2.49 (quotient category).
/-- Uniqueness of the induced functor. -/
theorem quotientLift_unique
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    (r : HomRel C)
    (F : C ⥤ D)
    (H : ∀ (x y : C) (f₁ f₂ : x ⟶ y), r f₁ f₂ → F.map f₁ = F.map f₂)
    (Φ : quotientCategory r ⥤ D)
    (hΦ : quotientFunctor r ⋙ Φ = F) :
    Φ = quotientLift r F H :=
  CategoryTheory.Quotient.lift_unique r F H Φ hΦ

-- Lean definition: congruence.
/-- For a congruence, the quotient identifies exactly the related arrows. -/
theorem quotientFunctor_map_eq_iff
    {C : Type u}
    [Category.{v} C]
    (r : HomRel C)
    [CategoryTheory.Congruence r]
    {X Y : C}
    (f f' : X ⟶ Y) :
    (quotientFunctor r).map f = (quotientFunctor r).map f' ↔ r f f' :=
  CategoryTheory.Quotient.functor_map_eq_iff r f f'

end CategoriesBook.Ch2
