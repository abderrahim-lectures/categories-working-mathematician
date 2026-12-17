import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Parametrized
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Subobject.Classifier.Defs
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Data.Set.Image

set_option linter.style.haveILetI false

/-!
# Categories for the Working Mathematician — Chapter IV, Lean companion

Cartesian closed categories, subsets, and elementary topoi.
The file records the cartesian closed structure of `Set`, the subobject
classifier, and the definition of an elementary topos.
Each declaration here is cited by a `lean` tag in the LaTeX chapter.
The definitions and main results of Mac Lane's Chapter IV are expressed
through Mathlib's adjunction API (`F ⊣ G`, `Adjunction.homEquiv`, units
and counits), with explicit proofs.
-/

namespace CategoriesBook.Ch4

universe u v

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits

noncomputable section


/-! ## Section 6. Cartesian closed categories -/

-- Lean definition: cartesian closed category (Definition 4.25).
/-- Definition: a cartesian closed category is a category with chosen finite
products in which every functor `- × b` has a right adjoint. Mathlib records
this as `CartesianMonoidalCategory` together with `MonoidalClosed`. -/
class IsCartesianClosed
    (C : Type u) [Category.{v} C]
    extends CartesianMonoidalCategory C, MonoidalClosed C

-- Lean example: the category of sets is cartesian closed (Example 4.26).
/-- Example: the category of sets is cartesian closed. -/
instance typesCartesianClosed : IsCartesianClosed (Type u) where

-- Lean example: the category of sets is cartesian closed (Example 4.26).
/-- Example: for a set `B`, the functor `B × -` is left adjoint to
`c ↦ hom(B, c)`; this is the exponential `c^B` in `Set`. -/
def typesCurryAdjunction (B : Type u) :
    MonoidalCategory.tensorLeft B ⊣ coyoneda.obj (Opposite.op B) :=
  Types.tensorProductAdjunction B

/-! ## Section 9. Subsets and characteristic functions -/

-- Lean definition: characteristic function of a subset.
/-- Definition: the characteristic function of a subset `S ⊆ X`, valued in
`Bool`. It takes `true` on `S` and `false` outside `S`. -/
def characteristicFunction
    {X : Type u} (S : Set X) (x : X) :
    Bool := by
  -- Decide membership and return the matching Boolean.
  classical
  exact if x ∈ S then true else false

-- Lean definition: characteristic function of a subset.
/-- The characteristic function takes the value `true` exactly on `S`. -/
theorem characteristicFunction_eq_true_iff
    {X : Type u} (S : Set X) (x : X) :
    characteristicFunction S x = true ↔ x ∈ S := by
  classical
  -- Unfold the definition, then split on `x ∈ S`.
  unfold characteristicFunction
  by_cases h : x ∈ S
  · -- Inside `S` the definition gives `true`.
    rw [ite_eq_left h]
    constructor
    · intro _
      exact h
    · intro _
      rfl
  · -- Outside `S` the definition gives `false`.
    rw [ite_eq_right h]
    constructor
    · intro htrue
      cases htrue
    · intro hmem
      exact absurd hmem h

-- Lean definition: subobject classifier (Definition 4.34).
/-- Definition: a monomorphism `t : T ⟶ Ω` is a subobject classifier when
every monomorphism `m : U ⟶ X` is a pullback of `t` in a unique way. -/
def subobjectClassifierDef
    {C : Type u} [Category.{v} C]
    (T Ω : C) (ht : IsTerminal T) (t : T ⟶ Ω) :
    Prop :=
  Mono t ∧
    ∀ {U X : C} (m : U ⟶ X) [Mono m],
      ∃! (χ : X ⟶ Ω), IsPullback m (ht.from U) χ t

/-! ## Section 10. Categories like sets -/

-- Lean definition: elementary topos (Definition 4.37).
/-- Definition: an elementary topos is a category with finite limits and a
subobject classifier, and which is cartesian closed. The cartesian closed
structure is recorded by the two typeclass assumptions. -/
def elementaryToposDef
    (C : Type u)
    [Category.{v} C]
    [CartesianMonoidalCategory C]
    [MonoidalClosed C] :
    Prop :=
  CategoryTheory.Limits.HasFiniteLimits C ∧ HasSubobjectClassifier C

end

end CategoriesBook.Ch4
