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

2-categories, adjunctions and 2-functors (Mac Lane XII.3 and XII.4).
-/

noncomputable section

namespace CategoriesBook.Ch12

open CategoryTheory CategoryTheory.Limits

universe u v w

/-! ## 3. 2-categories -/

-- Lean definition: 2-category (Definition 12.11).
/-- A 2-category is a strict bicategory (Mac Lane XII.3). In Mathlib the
condition is `CategoryTheory.Bicategory.Strict`. -/
abbrev TwoCategory
    (B : Type u) [CategoryTheory.Bicategory.{w, v, u} B] : Prop :=
  CategoryTheory.Bicategory.Strict (B := B)

-- Lean example: the 2-category Cat (Example 12.12).
/-- The category `Cat` of small categories, functors and natural
transformations is a 2-category. -/
theorem cat_is_two_category :
    CategoryTheory.Bicategory.Strict (B := CategoryTheory.Cat.{v, u}) :=
  inferInstance

-- Lean proof of Proposition 12.13 (middle four exchange).
/-- The middle four exchange law: horizontal and vertical composition of
2-cells commute (Mac Lane XII.3, equation (9)). -/
theorem middle_four_exchange
    {B : Type u} [CategoryTheory.Bicategory.{w, v, u} B]
    {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c}
    (η : f ⟶ g) (θ : h ⟶ i) :
    CategoryTheory.Bicategory.whiskerLeft f θ ≫
        CategoryTheory.Bicategory.whiskerRight η i =
    CategoryTheory.Bicategory.whiskerRight η h ≫
        CategoryTheory.Bicategory.whiskerLeft g θ :=
  CategoryTheory.Bicategory.whisker_exchange η θ

/-! ## 4. Operations in 2-categories -/

-- Lean definition: adjunction in a 2-category (Definition 12.14).
/-- An adjunction `f ⊣ g` in a 2-category, with unit and counit satisfying
the two triangle identities (Mac Lane XII.4). -/
abbrev TwoAdjunction
    {B : Type u} [CategoryTheory.Bicategory.{w, v, u} B]
    {a b : B} (f : a ⟶ b) (g : b ⟶ a) :=
  CategoryTheory.Bicategory.Adjunction f g

-- Lean definition: 2-functor (Definition 12.15).
/-- A 2-functor between 2-categories is a strict pseudofunctor. -/
abbrev TwoFunctor
    (B : Type u) [CategoryTheory.Bicategory.{w, v, u} B]
    (C : Type u) [CategoryTheory.Bicategory.{w, v, u} C] :=
  CategoryTheory.StrictPseudofunctor B C

end CategoriesBook.Ch12
