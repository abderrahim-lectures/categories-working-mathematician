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

Limits and completeness of categories (Sections 1 to 3).
-/

namespace CategoriesBook.Ch5

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## 1. Creation of limits -/

-- Lean definition: small-complete category (Definition 5.1).
/-- A category is small-complete when every small diagram in it has a limit. -/
def SmallComplete
    (C : Type u)
    [Category.{v} C] :
    Prop :=
  HasLimits C

-- Lean definition: creates limits (Definition 5.4).
/-- A functor `V : A -> X` creates limits for a diagram `F : J -> A` when
every limiting cone of `F` composed with `V` lifts uniquely to a limiting cone
of `F`. -/
def CreatesLimitsFor
    {A X : Type u}
    [Category.{v} A]
    [Category.{v} X]
    {J : Type u}
    [Category.{v} J]
    (F : Functor J A)
    (V : Functor A X) :=
  -- Mathlib's `CreatesLimit` is the same notion.
  CategoryTheory.CreatesLimit F V

-- Lean proof of Theorem 5.2 (completeness of sets).
/-- Theorem 1 (Completeness of Set): the category of types has all small limits. -/
theorem set_complete :
    SmallComplete (Type u) := by
  -- Unfold the definition to the universe level expected by Mathlib.
  change HasLimitsOfSize.{u, u} (Type u)
  -- Mathlib already knows that `Type u` has small limits.
  infer_instance

-- Lean proof of Theorem 5.5 (the forgetful functor from groups creates limits).
/-- Theorem 3: the forgetful functor from groups to types creates limits. -/
@[instance_reducible]
noncomputable
def grp_forget_creates_limits :
    CategoryTheory.CreatesLimits (forget GrpCat.{u}) := by
  -- Mathlib proves this instance directly.
  infer_instance

/-! ## 2. Limits by products and equalizers -/

-- Lean proof of Theorem 5.8 (limits from products and equalizers).
/-- Theorem 1: a category with products and equalizers has all small limits. -/
theorem limits_from_products_and_equalizers
    {C : Type u}
    [Category.{v} C]
    [HasProducts.{w} C]
    [HasEqualizers C] :
    HasLimitsOfSize.{w, w} C :=
  -- Products give the shapes and equalizers enforce the compatibility laws.
  CategoryTheory.Limits.has_limits_of_hasEqualizers_and_products

-- Lean proof of Corollary 5.10 (finite limits from products and equalizers).
/-- Corollary 1: a category with finite products and equalizers has all finite
limits. -/
theorem finite_limits_from_products_and_equalizers
    {C : Type u}
    [Category.{v} C]
    [HasFiniteProducts C]
    [HasEqualizers C] :
    HasFiniteLimits C :=
  -- The same construction works with finite products.
  CategoryTheory.Limits.hasFiniteLimits_of_hasEqualizers_and_finite_products

-- Lean proof of Proposition 5.12 (a small-complete small category is a preorder).
/-- Proposition 3 (Freyd): a small-complete small category is a preorder
(the greatest-lower-bound part is the product part of `HasLimits C`). -/
theorem small_complete_is_thin
    {C : Type u}
    [SmallCategory C]
    [HasLimits C] :
    Quiver.IsThin C := by
  -- Mathlib derives the thinness instance from completeness.
  infer_instance

/-! ## 3. Limits with parameters -/

-- Lean proof of Corollary 5.14 (small-complete functor categories).
/-- Corollary of Theorem 1: if `X` is small-complete, so is every functor
category `P -> X`; limits are computed pointwise. -/
theorem functor_category_smallComplete
    {X : Type u}
    [Category.{v} X]
    {P : Type v}
    [Category.{v} P]
    (hX : SmallComplete X) :
    SmallComplete (Functor P X) := by
  -- Unpack the hypothesis into Mathlib's `HasLimits`.
  have : HasLimits X := hX
  -- Move to the universe level required by the functor category instance.
  change HasLimitsOfSize.{v, v} (Functor P X)
  infer_instance

-- Lean proof of Theorem 5.13 (limits with parameters).
/-- Theorem 1 (limits with parameters): if each evaluation `E_p S` has a limit
cone `L p`, then stitching these cones together gives a limit cone for `S` in
the functor category. -/
def limits_with_parameters
    {X : Type u}
    [Category.{v} X]
    {P : Type v}
    [Category.{v} P]
    {J : Type v}
    [Category.{v} J]
    (S : Functor J (Functor P X))
    (L : ∀ p : P, LimitCone (S.flip.obj p)) :
    IsLimit (combineCones S L) :=
  -- Mathlib builds the limit from the family of pointwise limit cones.
  combinedIsLimit S L

end CategoriesBook.Ch5
