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

Preservation of limits by functors (Section 4).
-/

namespace CategoriesBook.Ch5

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## 4. Preservation of limits -/

-- Lean definition: continuous functor (Definition 5.16).
/-- A continuous functor preserves all small limits. -/
def ContinuousFunctor
    {C : Type u}
    [Category.{v} C]
    {D : Type u}
    [Category.{v} D]
    (H : Functor C D) :
    Prop :=
  -- `PreservesLimits` is Mathlib's name for continuity.
  PreservesLimits H

-- Lean proof of Theorem 5.17 (hom-functors preserve limits).
/-- Theorem 1: each covariant hom-functor `C(c, -)` preserves all limits. -/
theorem hom_functor_preserves_limits
    {C : Type u}
    [Category.{v} C]
    (c : C) :
    PreservesLimits (coyoneda.obj (op c) : Functor C (Type v)) := by
  -- Work at the universe level where `C` is small.
  change PreservesLimitsOfSize.{v, v} (coyoneda.obj (op c))
  -- Mathlib has the instance for representable functors.
  infer_instance

-- Lean proof of Theorem 5.18 (preservation from creation).
/-- Theorem 2: if `V` creates the limits of `F` and `F` composed with `V` has
a limit, then `V` preserves the limit of `F`. -/
theorem preserves_limit_of_creates
    {A X : Type u}
    [Category.{v} A]
    [Category.{v} X]
    {J : Type u}
    [Category.{v} J]
    {F : Functor J A}
    {V : Functor A X}
    [CreatesLimit F V]
    [HasLimit (Functor.comp F V)] :
    PreservesLimit F V :=
  -- A created limit is preserved by the creating functor.
  CategoryTheory.preservesLimit_of_createsLimit_and_hasLimit F V

-- Lean definition: projective object (Definition 5.19).
/-- An object `p` is projective when every arrow from `p` factors through
every epi. -/
def IsProjective
    {C : Type u}
    [Category.{v} C]
    (p : C) :
    Prop :=
  -- For every epi `g : b -> c`, every arrow `p -> c` lifts to `b`.
  forall {b c : C} (g : Quiver.Hom b c) [Epi g] (h : Quiver.Hom p c),
    exists (h' : Quiver.Hom p b), CategoryStruct.comp h' g = h

-- Lean definition: injective object (Definition 5.20).
/-- An object `q` is injective when every arrow to `q` factors through
every mono. -/
def IsInjective
    {C : Type u}
    [Category.{v} C]
    (q : C) :
    Prop :=
  -- For every mono `m : a -> b`, every arrow `a -> q` extends to `b`.
  forall {a b : C} (m : Quiver.Hom a b) [Mono m] (h : Quiver.Hom a q),
    exists (h' : Quiver.Hom b q), CategoryStruct.comp m h' = h

end CategoriesBook.Ch5
