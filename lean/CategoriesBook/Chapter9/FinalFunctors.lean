import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Categories for the Working Mathematician — Chapter IX, Lean companion

Final functors and their colimits.

Each declaration matches a `\lean{...}` tag in the LaTeX chapter.
-/

noncomputable section

namespace CategoriesBook.Ch9

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u₁ v₁ u₂ v₂

/-! ## 3. Final functors -/

-- Lean definition: final functor (Definition 9.3.1).
/-- A functor is final when every comma category `(k ↓ L)` is nonempty and
connected. -/
abbrev IsFinal
    {J : Type u}
    [Category.{v} J]
    {J' : Type u₁}
    [Category.{v₁} J']
    (L : J' ⥤ J) :
    Prop :=
  CategoryTheory.Functor.Final L

-- Lean proof of Theorem 9.3.2 (existence of the colimit).
/-- A final functor reflects the existence of colimits. -/
theorem final_colimit_exists
    {J : Type u}
    [Category.{v} J]
    {J' : Type u₁}
    [Category.{v₁} J']
    {X : Type w}
    [Category.{v₂} X]
    (L : J' ⥤ J)
    [CategoryTheory.Functor.Final L]
    (F : J ⥤ X)
    [HasColimit (L ⋙ F)] :
    HasColimit F :=
  -- Pull a colimit back along the final functor `L`.
  CategoryTheory.Functor.Final.hasColimit_of_comp L (G := F)

-- Lean proof of Theorem 9.3.2 (comparison isomorphism).
/-- The canonical map from the colimit over `L` to the colimit is an
isomorphism. -/
def final_colimit_iso
    {J : Type u}
    [Category.{v} J]
    {J' : Type u₁}
    [Category.{v₁} J']
    {X : Type w}
    [Category.{v₂} X]
    (L : J' ⥤ J)
    [CategoryTheory.Functor.Final L]
    (F : J ⥤ X)
    [HasColimit F] :
    colimit (L ⋙ F) ≅ colimit F :=
  -- This is the comparison isomorphism from Mathlib.
  CategoryTheory.Functor.Final.colimitIso L F

-- Lean code for Exercise 9.3.2.
/-- A composite of final functors is final. -/
theorem final_comp
    {J : Type u}
    [Category.{v} J]
    {J' : Type u₁}
    [Category.{v₁} J']
    {J'' : Type u₂}
    [Category.{v₂} J'']
    (L : J' ⥤ J)
    (M : J'' ⥤ J')
    [CategoryTheory.Functor.Final L]
    [CategoryTheory.Functor.Final M] :
    CategoryTheory.Functor.Final (M ⋙ L) :=
  -- Apply the composition lemma with `M` first and then `L`.
  CategoryTheory.Functor.final_comp M L

end CategoriesBook.Ch9
