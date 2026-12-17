import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Categories for the Working Mathematician — Chapter II, Lean companion

Functor categories and the category of all categories: the functor
category, vertical and horizontal composition of natural
transformations, the induced functor on functor categories, and the
interchange law.
Each declaration matches a `lean` tag in the LaTeX chapter.
-/

namespace CategoriesBook.Ch2

universe u v

open CategoryTheory Opposite

/-! ## 4. Functor Categories -/

-- Lean definition: functor category and vertical composition.
/-- The functor category `C ⥤ D` has functors as objects and natural
transformations as arrows. -/
@[instance_reducible]
def functorCategory
    (C D : Type u)
    [Category.{v} C]
    [Category.{v} D] :
    Category.{max u v} (C ⥤ D) :=
  inferInstance

-- Lean definition: functor category and vertical composition.
/-- Vertical composition of natural transformations, written `τ · σ` by
Mac Lane. -/
def natTransComp
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    {R S T : C ⥤ D}
    (σ : R ⟶ S)
    (τ : S ⟶ T) :
    R ⟶ T :=
  σ ≫ τ

-- Lean definition: functor category and vertical composition.
/-- The components of a vertical composite. -/
theorem natTransComp_app
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    {R S T : C ⥤ D}
    (σ : R ⟶ S)
    (τ : S ⟶ T)
    (c : C) :
    (natTransComp σ τ).app c = σ.app c ≫ τ.app c :=
  rfl

-- Lean example: the arrow category.
/-- The category of arrows `B^2` of a category `B`. -/
def arrowCategory
    (B : Type u)
    [Category.{v} B] :=
  CategoryTheory.Arrow B

-- Lean definition: the induced functor on functor categories.
/-- The functor `F^G : B^C → B'^C'` induced by `F : B ⥤ B'` and
`G : C' ⥤ C`. -/
def functorCategoryMap
    {B B' C C' : Type u}
    [Category.{v} B]
    [Category.{v} B']
    [Category.{v} C]
    [Category.{v} C']
    (F : B ⥤ B')
    (G : C' ⥤ C) :
    (C ⥤ B) ⥤ (C' ⥤ B') where
  obj S := G ⋙ S ⋙ F
  map τ := Functor.whiskerLeft G (Functor.whiskerRight τ F)

/-! ## 5. The Category of All Categories -/

-- Lean definition: horizontal composition.
/-- Horizontal composition of natural transformations. -/
def natTransHcomp
    {C D E : Type u}
    [Category.{v} C]
    [Category.{v} D]
    [Category.{v} E]
    {S T : C ⥤ D}
    {S' T' : D ⥤ E}
    (τ : S ⟶ T)
    (τ' : S' ⟶ T') :
    S ⋙ S' ⟶ T ⋙ T' :=
  CategoryTheory.NatTrans.hcomp τ τ'

-- Lean definition: horizontal composition.
/-- Formula (2) for the component of a horizontal composite. -/
theorem natTransHcomp_app
    {C D E : Type u}
    [Category.{v} C]
    [Category.{v} D]
    [Category.{v} E]
    {S T : C ⥤ D}
    {S' T' : D ⥤ E}
    (τ : S ⟶ T)
    (τ' : S' ⟶ T')
    (c : C) :
    (natTransHcomp τ τ').app c = τ'.app (S.obj c) ≫ T'.map (τ.app c) :=
  rfl

-- Lean definition: horizontal composition.
/-- The second expression for the component of a horizontal composite. -/
theorem natTransHcomp_app'
    {C D E : Type u}
    [Category.{v} C]
    [Category.{v} D]
    [Category.{v} E]
    {S T : C ⥤ D}
    {S' T' : D ⥤ E}
    (τ : S ⟶ T)
    (τ' : S' ⟶ T')
    (c : C) :
    (natTransHcomp τ τ').app c = S'.map (τ.app c) ≫ τ'.app (T.obj c) := by
  -- Rewrite with the first formula, then use naturality of `τ'`.
  rw [natTransHcomp_app]
  exact (τ'.naturality (τ.app c)).symm

-- Lean proof of Theorem 2.31 (the interchange law).
/-- The interchange law (5), Theorem 1. -/
theorem interchange
    {C D E : Type u}
    [Category.{v} C]
    [Category.{v} D]
    [Category.{v} E]
    {R S T : C ⥤ D}
    {R' S' T' : D ⥤ E}
    (σ : R ⟶ S)
    (τ : S ⟶ T)
    (σ' : R' ⟶ S')
    (τ' : S' ⟶ T') :
    natTransHcomp (σ ≫ τ) (σ' ≫ τ') =
      natTransHcomp σ σ' ≫ natTransHcomp τ τ' :=
  CategoryTheory.NatTrans.exchange σ τ σ' τ'

end CategoriesBook.Ch2
