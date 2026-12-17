import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

/-!
# Categories for the Working Mathematician — Chapter XII, Lean companion

The nerve of a category and its face maps (Mac Lane XII.2).
-/

noncomputable section

namespace CategoriesBook.Ch12

open CategoryTheory CategoryTheory.Limits

universe u v w

/-! ## 2. The nerve of a category -/

-- Lean definition: simplices of the nerve (Definition 12.6).
/-- The type of `n`-simplices of the nerve of a category: length `n`
composable strings of arrows (Mac Lane XII.2). -/
abbrev nerveSimplex (C : Type u) [Category.{v} C] (n : ℕ) :=
  ComposableArrows C n

-- Lean definition: the nerve as a simplicial set (Definition 12.6).
/-- The nerve of a category, as a simplicial set (Mac Lane XII.2). -/
def nerveSimplicialSet (C : Type u) [Category.{v} C] : SSet.{max u v} :=
  nerve C

-- Lean proof of Proposition 12.8 (first face).
/-- The first face map deletes the first arrow of a composable pair. -/
theorem nerve_face_zero
    {C : Type u} [Category.{v} C]
    {X₀ X₁ X₂ : C} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (nerve C).δ 0 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ g :=
  nerve.δ₀_mk₂_eq f g

-- Lean proof of Proposition 12.9 (middle face).
/-- The middle face map replaces a composable pair by its composite. -/
theorem nerve_face_middle
    {C : Type u} [Category.{v} C]
    {X₀ X₁ X₂ : C} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (nerve C).δ 1 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ (f ≫ g) :=
  nerve.δ₁_mk₂_eq f g

-- Lean proof of Proposition 12.10 (last face).
/-- The last face map deletes the last arrow of a composable pair. -/
theorem nerve_face_last
    {C : Type u} [Category.{v} C]
    {X₀ X₁ X₂ : C} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (nerve C).δ 2 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ f :=
  nerve.δ₂_mk₂_eq f g

end CategoriesBook.Ch12
