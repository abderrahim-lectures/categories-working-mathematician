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

Adjoints and limits in the category of topological spaces (Section 9).
-/

namespace CategoriesBook.Ch5

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## 9. Adjoints in topology -/

-- Lean proof: the forgetful functor Top -> Set has a left adjoint (discrete topology).
/-- The forgetful functor `Top -> Set` has a left adjoint, the discrete
topology. -/
theorem top_forget_has_left_adjoint :
    (forget TopCat.{u}).IsRightAdjoint :=
  -- Mathlib provides the discrete topology adjunction.
  inferInstance

-- Lean proof: the forgetful functor Top -> Set has a right adjoint
-- (indiscrete topology).
/-- The forgetful functor `Top -> Set` has a right adjoint, the indiscrete
topology. -/
theorem top_forget_has_right_adjoint :
    (forget TopCat.{u}).IsLeftAdjoint :=
  -- Mathlib provides the indiscrete topology adjunction.
  inferInstance

-- Lean proof: the category Top is complete.
/-- The category of topological spaces is complete. -/
theorem top_complete :
    HasLimits TopCat.{u} :=
  -- Mathlib has the limit instance for `TopCat`.
  inferInstance

end CategoriesBook.Ch5
