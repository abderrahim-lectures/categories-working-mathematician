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

Bicategories, the pentagon axiom and examples (Mac Lane XII.6 and XII.7).
-/

noncomputable section

namespace CategoriesBook.Ch12

open CategoryTheory CategoryTheory.Limits

universe u v w

/-! ## 6. Bicategories -/

-- Lean definition: bicategory (Definition 12.19).
set_option linter.checkUnivs false in
/-- The type of bicategory structures on `B`, following Mathlib. -/
abbrev Bicategory (B : Type u) :=
  CategoryTheory.Bicategory.{w, v, u} B

-- Lean proof of Proposition 12.21 (pentagon axiom).
/-- The pentagon coherence axiom for the associator of a bicategory
(Mac Lane XII.6, diagram (7)). -/
theorem bicategory_pentagon
    {B : Type u} [CategoryTheory.Bicategory.{w, v, u} B]
    {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    CategoryTheory.Bicategory.whiskerRight
        (CategoryTheory.Bicategory.associator f g h).hom i ≫
      (CategoryTheory.Bicategory.associator f (g ≫ h) i).hom ≫
      CategoryTheory.Bicategory.whiskerLeft f
        (CategoryTheory.Bicategory.associator g h i).hom =
    (CategoryTheory.Bicategory.associator (f ≫ g) h i).hom ≫
      (CategoryTheory.Bicategory.associator f g (h ≫ i)).hom :=
  CategoryTheory.Bicategory.pentagon f g h i

/-! ## 7. Examples of bicategories -/

-- Lean example: monoidal categories as bicategories (Example 12.22).
/-- Every monoidal category gives a bicategory with one 0-cell: its objects
are the 1-cells, its tensor product is horizontal composition, and its arrows
are the 2-cells (Mac Lane XII.7). -/
abbrev monoidalToBicategory
    (C : Type u) [Category.{v} C] [MonoidalCategory C] :=
  CategoryTheory.MonoidalSingleObj C

-- Lean example: the bicategory attached to a monoidal category (Example 12.22).
set_option warn.classDefReducibility false in
/-- The one-object bicategory attached to a monoidal category is a
bicategory. -/
def monoidalToBicategory_is_bicategory
    (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    CategoryTheory.Bicategory.{v, u, 0} (monoidalToBicategory C) :=
  inferInstance

end CategoriesBook.Ch12
