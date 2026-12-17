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

Freyd's adjoint functor theorem and the special adjoint functor theorem
(Sections 6 and 8).
-/

namespace CategoriesBook.Ch5

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## 6. Freyd's adjoint functor theorem -/

-- Lean definition: solution set condition (Definition 5.24).
/-- The solution set condition for a functor `G : D -> C`: for every object `A`
of `C`, a small family of arrows `A -> G(B_i)` such that every arrow
`A -> G(X)` factors through one of them. -/
def SolutionSetCondition
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    (G : Functor D C) :
    Prop :=
  -- This is Mathlib's solution set condition, at universe level `v`.
  CategoryTheory.SolutionSetCondition.{v} G

-- Lean proof of Theorem 5.25 (Freyd adjoint functor theorem).
/-- Theorem 2 (Freyd adjoint functor theorem): if `D` is small-complete with
small hom-sets, then `G : D -> C` has a left adjoint if and only if it preserves
all small limits and satisfies the solution set condition. -/
theorem freyd_adjoint_functor_theorem
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    [HasLimits D]
    [LocallySmall.{v} D]
    (G : Functor D C) :
    G.IsRightAdjoint ↔ PreservesLimits G ∧ SolutionSetCondition G := by
  constructor
  · -- Forward direction: a right adjoint preserves limits and satisfies the
    -- solution set condition.
    intro h
    exact ⟨inferInstance,
      CategoryTheory.solutionSetCondition_of_isRightAdjoint G⟩
  · -- Backward direction: preservation and the solution set condition give
    -- the right adjoint.
    rintro ⟨hP, hS⟩
    exact CategoryTheory.isRightAdjoint_of_preservesLimits_of_solutionSetCondition
      G hS

/-! ## 8. The special adjoint functor theorem -/

-- Lean definition: well-powered category (Definition 5.31).
/-- A category is well-powered when the subobjects of each object form a small
set. -/
def WellPoweredCategory
    (C : Type u)
    [Category.{v} C]
    [LocallySmall.{v} C] :
    Prop :=
  -- Mathlib's `WellPowered` needs small hom-sets, so `LocallySmall` is a
  -- binder of this definition.
  WellPowered.{v} C

-- Lean proof of Theorem 5.39 (special initial-object theorem).
/-- Theorem 1 (special initial-object theorem): a small-complete category with
small hom-sets and a small cogenerating set has an initial object. -/
theorem special_initial_object_theorem
    {C : Type u}
    [Category.{v} C]
    [LocallySmall.{v} C]
    [WellPowered.{v} C]
    [HasLimits C]
    {P : ObjectProperty C}
    [ObjectProperty.Small.{v} P]
    (hP : P.IsCoseparating) :
    HasInitial C :=
  -- The coseparating family supplies the initial object.
  CategoryTheory.hasInitial_of_isCoseparating hP

-- Lean proof of Theorem 5.41 (special adjoint functor theorem).
/-- Theorem 2 (special adjoint functor theorem): a functor from a small-complete,
well-powered category with small hom-sets and a small cogenerating set has a
left adjoint exactly when it preserves small limits. -/
theorem special_adjoint_functor_theorem
    {A X : Type u}
    [Category.{v} A]
    [Category.{v} X]
    [HasLimits A]
    [LocallySmall.{v} A]
    [LocallySmall.{v} X]
    [WellPowered.{v} A]
    {P : ObjectProperty A}
    [ObjectProperty.Small.{v} P]
    (hP : P.IsCoseparating)
    (G : Functor A X) :
    G.IsRightAdjoint ↔ PreservesLimits G := by
  constructor
  · -- A right adjoint automatically preserves limits.
    intro h
    infer_instance
  · -- The special adjoint functor theorem supplies the right adjoint.
    intro h
    exact
      CategoryTheory.isRightAdjoint_of_preservesLimits_of_isCoseparating hP G

end CategoriesBook.Ch5
