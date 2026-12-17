import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.SingleObj

/-!
# Categories for the Working Mathematician — Chapter I, Lean companion

Natural transformations: the identity natural transformation and its component.
-/

namespace CategoriesBook.Ch1

universe u v

open CategoryTheory

/-! ## 4. Natural transformations -/

-- Mathlib calls the identity natural transformation `NatTrans.id`.
-- Lean example: identity natural transformations.
/-- Every functor has an identity natural transformation. -/
def idNatTrans
    {C : Type u}
    [CategoryTheory.Category.{v} C]
    {D : Type u}
    [CategoryTheory.Category.{v} D]
    (F : CategoryTheory.Functor C D) :
    CategoryTheory.NatTrans F F :=
  CategoryTheory.NatTrans.id F

-- Lean example: component of the identity natural transformation.
/-- The component of the identity natural transformation is an identity arrow. -/
theorem idNatTrans_app
    {C : Type u}
    [CategoryTheory.Category.{v} C]
    {D : Type u}
    [CategoryTheory.Category.{v} D]
    (F : CategoryTheory.Functor C D)
    (X : C) :
    (idNatTrans F).app X = 𝟙 (F.obj X) :=
  CategoryTheory.NatTrans.id_app' F X

end CategoriesBook.Ch1
