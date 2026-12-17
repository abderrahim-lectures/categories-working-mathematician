import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Algebra.Category.MonCat.Adjunctions
import Mathlib.Topology.Category.CompactlyGenerated
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Categories for the Working Mathematician — Chapter VII: Monoidal categories

Lean companion for Chapter VII, Sections 1 and 7. Each declaration matches a
`\lean{...}` tag in the LaTeX chapter: strict and relaxed monoidal categories,
the monoidal structure on types and endofunctors, and the symmetric and closed
structures on types.
-/

namespace CategoriesBook.Ch7

universe u v

open CategoryTheory
open scoped CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalCategory

/-! ## 1. Monoidal categories -/

-- Lean definition: strict monoidal category.
/-- A strict monoidal category in the sense of Mac Lane. The tensor product
is a bifunctor, the unit object is strict on both sides, and associativity
and the unit laws are equalities both on objects and on arrows. -/
structure StrictMonoidalCategory (C : Type u) [Category.{v} C] where
  -- The tensor product bifunctor.
  tensor : C × C ⥤ C
  -- The unit object.
  unit : C
  -- Associativity holds on objects.
  assoc_obj : ∀ (a b c : C),
    tensor.obj (tensor.obj (a, b), c) = tensor.obj (a, tensor.obj (b, c))
  -- The left unit law holds on objects.
  unit_left : ∀ (c : C), tensor.obj (unit, c) = c
  -- The right unit law holds on objects.
  unit_right : ∀ (c : C), tensor.obj (c, unit) = c
  -- Naturality of the associator on arrows.
  assoc_hom : ∀ {a b c a' b' c' : C} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
    tensor.map (tensor.map (f, g), h) ≫ eqToHom (assoc_obj a' b' c') =
      eqToHom (assoc_obj a b c) ≫ tensor.map (f, tensor.map (g, h))
  -- Naturality of the left unitor on arrows.
  unit_left_hom : ∀ {a a' : C} (f : a ⟶ a'),
    tensor.map (𝟙 unit, f) ≫ eqToHom (unit_left a') =
      eqToHom (unit_left a) ≫ f
  -- Naturality of the right unitor on arrows.
  unit_right_hom : ∀ {a a' : C} (f : a ⟶ a'),
    tensor.map (f, 𝟙 unit) ≫ eqToHom (unit_right a') =
      eqToHom (unit_right a) ≫ f

-- Lean definition: monoidal category.
/-- A (relaxed) monoidal category in the sense of Mac Lane: a category with a
bifunctor, a unit object, and natural associativity and unit isomorphisms
satisfying the pentagon and triangle axioms. -/
abbrev monoidalCategory (C : Type u) [Category.{v} C] :=
  MonoidalCategory.{v} C

-- Lean example: the category of types is monoidal.
/-- Example 1: the category of types with the cartesian product is monoidal. -/
@[instance_reducible]
def typesMonoidalCategory : MonoidalCategory (Type u) :=
  inferInstance

-- Lean example: tensor product of types.
/-- On types, the tensor product is the cartesian product. -/
theorem types_tensor_prod (X Y : Type u) : (X ⊗ Y) = (X × Y) :=
  rfl

-- Lean example: tensor unit of types.
/-- On types, the tensor unit is a one-point type. -/
theorem types_tensor_unit : (𝟙_ (Type u)) = PUnit.{u + 1} :=
  rfl

-- Lean example: endofunctors form a monoidal category.
/-- Example 2 (End(X)): endofunctors of a category form a strict monoidal
category under composition, presented here as the Mathlib monoidal structure. -/
@[instance_reducible]
def endofunctorMonoidal (C : Type u) [Category.{v} C] :
    MonoidalCategory (C ⥤ C) :=
  endofunctorMonoidalCategory C

/-! ## 7. Closed categories -/

-- Lean definition: types as a symmetric monoidal category.
/-- The category of types is a symmetric monoidal category. -/
@[instance_reducible]
def typesSymmetric : SymmetricCategory (Type u) :=
  inferInstance

-- Lean definition: types as a closed category.
/-- The category of types is closed monoidal: the cartesian product is a left
adjoint to the internal hom functor. -/
@[instance_reducible]
def typesMonoidalClosed : MonoidalClosed (Type u) :=
  inferInstance

end CategoriesBook.Ch7
