import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Categories for the Working Mathematician — Chapter IX, Lean companion

Filtered limits and the interchange of limits with filtered colimits.

Each declaration matches a `\lean{...}` tag in the LaTeX chapter. One
divergence from Mac Lane's text is recorded in a comment: the theorem on the
forgetful functor of groups proves preservation of filtered colimits (creation
is not formalized).
-/

noncomputable section

namespace CategoriesBook.Ch9

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u₁ v₁ u₂ v₂

/-! ## 1. Filtered limits -/

-- Lean definition: directed preorder (Definition 9.1.1).
/-- A preorder is directed when every pair of elements has an upper bound. -/
abbrev DirectedPreorder
    (P : Type u)
    [Preorder P] :
    Prop :=
  IsDirectedOrder P

-- Lean definition: filtered category (Definition 9.1.2).
/-- A category is filtered when Mac Lane's conditions (a), (b) and
non-emptiness hold. -/
abbrev Filtered
    (C : Type u)
    [Category.{v} C] :
    Prop :=
  CategoryTheory.IsFiltered C

-- Lean proof of Proposition 9.1.2.
/-- Every nonempty directed preorder, viewed as a category, is filtered. -/
theorem filtered_of_directed_preorder
    (P : Type u)
    [Preorder P]
    [DirectedPreorder P]
    [Nonempty P] :
    Filtered P :=
  -- Mathlib supplies this instance.
  inferInstance

-- Lean proof of Proposition 9.1.3.
/-- Every finite diagram in a filtered category admits a cocone. -/
theorem finite_diagram_cocone
    {C : Type u}
    [Category.{v} C]
    [CategoryTheory.IsFiltered C]
    {J : Type w}
    [SmallCategory J]
    [FinCategory J]
    (F : J ⥤ C) :
    Nonempty (Cocone F) :=
  -- Use the cocone constructed by Mathlib for filtered categories.
  CategoryTheory.IsFiltered.cocone_nonempty F

-- Lean proof of Proposition 9.1.5.
/-- The forgetful functor on groups preserves filtered colimits.

Mac Lane states that it creates filtered colimits. This declaration proves the
preservation half; creation is not formalized here. -/
theorem forget_grp_preserves_filtered_colimits :
    PreservesFilteredColimits (forget GrpCat.{u}) :=
  -- Mathlib supplies this instance.
  inferInstance

/-! ## 2. Interchange of limits -/

-- Lean definition: canonical interchange arrow (Definition 9.2.1).
/-- The canonical arrow `colim_j lim_p F(p, j) ⟶ lim_p colim_j F(p, j)`. -/
def interchangeMap
    {P J : Type u}
    [Category.{v} P]
    [Category.{v} J]
    {X : Type w}
    [Category.{v₁} X]
    [HasLimitsOfShape P X]
    [HasColimitsOfShape J X]
    (F : P × J ⥤ X) :
    colimit (Functor.curry.obj (CategoryTheory.Prod.swap J P ⋙ F) ⋙ lim) ⟶
      limit (Functor.curry.obj F ⋙ colim) :=
  -- This is Mathlib's canonical comparison map.
  colimitLimitToLimitColimit F

-- Lean proof of Theorem 9.2.2.
/-- Finite limits commute with filtered colimits in `Set`. -/
theorem filtered_colimit_commutes_finite_limit
    {P : Type u}
    [SmallCategory P]
    [FinCategory P]
    {J : Type u}
    [Category.{u} J]
    [IsFiltered J]
    (F : P × J ⥤ Type u) :
    IsIso (colimitLimitToLimitColimit F) :=
  -- Mathlib supplies this instance.
  inferInstance

end CategoriesBook.Ch9
