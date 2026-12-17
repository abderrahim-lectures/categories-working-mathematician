import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.SingleObj

/-!
# Categories for the Working Mathematician — Chapter I, Lean companion

Basic examples of categories: sets, preorders and monoids.
-/

namespace CategoriesBook.Ch1

universe u v

open CategoryTheory

/-! ## 1. Categories: basic examples -/

-- Mathlib already has this instance; the name makes it easy to cite.
-- Lean example: sets and functions.
/-- Example (Set). The category of types and functions. -/
def setCategory :
    CategoryTheory.Category (Type u) :=
  inferInstance

-- A preorder gives the only possible instance on that type.
-- Lean example: preorders.
/-- Example (preorder). A preorder, viewed as a category. -/
def preorderCategory
    (P : Type u)
    [Preorder P] :
    CategoryTheory.Category P :=
  inferInstance

-- The single object carries the elements of the monoid as its arrows.
-- Lean example: monoids.
/-- Example (monoid). A monoid is a category with one object. -/
def monoidCategory
    (M : Type u)
    [Monoid M] :
    CategoryTheory.Category (CategoryTheory.SingleObj M) :=
  inferInstance

end CategoriesBook.Ch1
