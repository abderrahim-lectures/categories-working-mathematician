import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Subobject.WellPowered
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Topology.Category.TopCat.Adjunctions
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Categories for the Working Mathematician - Chapter V, Lean companion

Adjunctions and limits (Section 5).
-/

namespace CategoriesBook.Ch5

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## 5. Adjoints on limits -/

-- Lean proof of Theorem 5.21 (right adjoints preserve limits).
/-- Theorem 1: a right adjoint preserves limits. -/
theorem right_adjoint_preserves_limits
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    {F : Functor C D}
    {G : Functor D C}
    (adj : Adjunction F G) :
    PreservesLimits G := by
  -- Reduce to preservation at the universe level of the categories.
  change PreservesLimitsOfSize.{v, v} G
  -- This is Mathlib's adjunction instance.
  exact adj.rightAdjoint_preservesLimits

-- Lean proof of Theorem 5.21 (cone form).
/-- Theorem 1, cone form: a right adjoint sends limiting cones to limiting
cones. -/
noncomputable
def right_adjoint_preserves_limit_cone
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    {F : Functor C D}
    {G : Functor D C}
    (adj : Adjunction F G)
    {J : Type v}
    [Category.{v} J]
    {T : Functor J D}
    (tau : Cone T)
    (h : IsLimit tau) :
    IsLimit (G.mapCone tau) := by
  -- The theorem above gives the preservation instance needed here.
  haveI : PreservesLimits G := right_adjoint_preserves_limits adj
  exact isLimitOfPreserves G h

end CategoriesBook.Ch5
