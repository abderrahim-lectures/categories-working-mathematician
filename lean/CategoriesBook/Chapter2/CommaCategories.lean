import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Categories for the Working Mathematician — Chapter II, Lean companion

Comma categories: the comma category `(T ↓ S)`, its projections and
structural natural transformation, and the categories of objects under
or over an object or a functor.
Each declaration matches a `lean` tag in the LaTeX chapter.
-/

namespace CategoriesBook.Ch2

universe u v

open CategoryTheory Opposite

/-! ## 6. Comma Categories -/

-- Lean definition: comma category.
/-- The comma category `(T ↓ S)` for functors `T : E ⥤ C` and `S : D ⥤ C`. -/
abbrev commaCategory
    {E D C : Type u}
    [Category.{v} E]
    [Category.{v} D]
    [Category.{v} C]
    (T : E ⥤ C)
    (S : D ⥤ C) :=
  CategoryTheory.Comma T S

-- Lean definition: comma category.
/-- The first projection from a comma category. -/
def commaFst
    {E D C : Type u}
    [Category.{v} E]
    [Category.{v} D]
    [Category.{v} C]
    (T : E ⥤ C)
    (S : D ⥤ C) :
    commaCategory T S ⥤ E :=
  CategoryTheory.Comma.fst T S

-- Lean definition: comma category.
/-- The second projection from a comma category. -/
def commaSnd
    {E D C : Type u}
    [Category.{v} E]
    [Category.{v} D]
    [Category.{v} C]
    (T : E ⥤ C)
    (S : D ⥤ C) :
    commaCategory T S ⥤ D :=
  CategoryTheory.Comma.snd T S

-- Lean definition: comma category.
/-- The natural transformation whose components are the arrows defining objects
of the comma category. -/
def commaNatTrans
    {E D C : Type u}
    [Category.{v} E]
    [Category.{v} D]
    [Category.{v} C]
    (T : E ⥤ C)
    (S : D ⥤ C) :
    commaFst T S ⋙ T ⟶ commaSnd T S ⋙ S :=
  CategoryTheory.Comma.natTrans T S

-- Lean definition: objects under and over an object.
/-- The category `(b ↓ C)` of objects under `b`. -/
def objectsUnder
    (C : Type u)
    [Category.{v} C]
    (b : C) :=
  CategoryTheory.Under b

-- Lean definition: objects under and over an object.
/-- The category `(C ↓ a)` of objects over `a`. -/
def objectsOver
    (C : Type u)
    [Category.{v} C]
    (a : C) :=
  CategoryTheory.Over a

-- Lean definition: objects under and over a functor.
/-- The category `(b ↓ S)` of objects `S`-under `b`. -/
def objectsUnderFunctor
    {D C : Type u}
    [Category.{v} D]
    [Category.{v} C]
    (b : C)
    (S : D ⥤ C) :=
  CategoryTheory.StructuredArrow b S

-- Lean definition: objects under and over a functor.
/-- The category `(T ↓ a)` of objects `T`-over `a`. -/
def objectsOverFunctor
    {E C : Type u}
    [Category.{v} E]
    [Category.{v} C]
    (T : E ⥤ C)
    (a : C) :=
  CategoryTheory.CostructuredArrow T a

end CategoriesBook.Ch2
