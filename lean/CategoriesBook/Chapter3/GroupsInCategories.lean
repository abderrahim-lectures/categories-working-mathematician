import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtCoyoneda

/-!
# Categories for the Working Mathematician — Chapter III, Lean companion

This file holds monoid and group objects in a cartesian monoidal category
from Chapter III, "Universals and Limits".
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace CategoriesBook.Ch3

universe u v

/-! ## 6. Groups in categories -/

section GroupsInCategories

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

-- Lean definition: monoid in a category.
/-- A monoid object in the cartesian monoidal category `C`. -/
abbrev MonoidIn (c : C) := MonObj c

-- Lean definition: group in a category.
/-- A group object in the cartesian monoidal category `C`. -/
abbrev GroupIn (c : C) := GrpObj c

-- Lean proof: monoids and groups correspond to representable functors.
/-- A monoid object on `c` exists if and only if `c` represents a functor
to monoids. -/
theorem monoid_in_category_iff_representableBy (c : C) :
    Nonempty (MonObj c) ↔
      ∃ (M : Cᵒᵖ ⥤ MonCat.{v}),
        Nonempty ((M ⋙ forget MonCat).RepresentableBy c) := by
  constructor
  · rintro ⟨h⟩
    -- Build the Yoneda functor to monoids and its representation.
    exact ⟨@yonedaMonObj C _ _ c h,
      ⟨@yonedaMonObjRepresentableBy C _ _ c h⟩⟩
  · rintro ⟨M, ⟨α⟩⟩
    -- A representing object gives a monoid structure.
    exact ⟨MonObj.ofRepresentableBy c M α⟩

-- Lean proof: monoids and groups correspond to representable functors.
/-- A group object on `c` exists if and only if `c` represents a functor
to groups. -/
theorem group_in_category_iff_representableBy (c : C) :
    Nonempty (GrpObj c) ↔
      ∃ (G : Cᵒᵖ ⥤ GrpCat.{v}),
        Nonempty ((G ⋙ forget GrpCat).RepresentableBy c) := by
  constructor
  · rintro ⟨h⟩
    -- Build the Yoneda functor to groups and its representation.
    exact ⟨@yonedaGrpObj C _ _ c h,
      ⟨@yonedaGrpObjRepresentableBy C _ _ c h⟩⟩
  · rintro ⟨G, ⟨α⟩⟩
    -- A representing object gives a group structure.
    exact ⟨GrpObj.ofRepresentableBy c G α⟩

end GroupsInCategories

end CategoriesBook.Ch3
