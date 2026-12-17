import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Functor.KanExtension.AdjunctionPreserves
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtCoyoneda
import Mathlib.CategoryTheory.Limits.Constructions.WeaklyInitial
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.ConeCategory
import Mathlib.CategoryTheory.PUnit

/-!
# Categories for the Working Mathematician — Chapter X, Lean companion

Each declaration matches a `\lean{...}` tag in the LaTeX chapter.
-/

namespace CategoriesBook.Ch10

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open Opposite

universe u v w

noncomputable section

/-! ## 2. Weak universality -/

section WeakUniversality

-- Lean definition: weak universal arrow (Definition 10.3).
/-- Definition 10.2.1 (Mac Lane, X.2): a weak universal arrow from `x` to `G`.
It is a pair `(r, w)` such that every map `f : x ⟶ G.obj a` factors as
`w ≫ G.map f'` for some `f' : r ⟶ a`. -/
def IsWeakUniversalArrow
    {A X : Type*} [Category* A] [Category* X]
    (G : A ⥤ X) (x : X) (r : A) (w : x ⟶ G.obj r) :
    Prop :=
  -- Every map out of `x` factors through `w`.
  ∀ (a : A) (f : x ⟶ G.obj a), ∃ f' : r ⟶ a, w ≫ G.map f' = f

-- Lean proof of Theorem 10.4 (Freyd's criterion).
/-- Theorem 10.2.2 (Mac Lane, X.2, Freyd): a complete category with small
hom-sets and products and wide equalizers has an initial object if and only if
it has a small weakly initial set. -/
theorem hasInitial_iff_small_weakly_initial_set
    {C : Type u} [Category.{v} C]
    [HasProducts.{w} C] [HasWideEqualizers.{w} C]
    [LocallySmall.{w} C] :
    HasInitial C ↔
      ∃ (ι : Type w) (B : ι → C), ∀ A : C, ∃ i : ι, Nonempty (B i ⟶ A) := by
  constructor
  · -- An initial object gives a weakly initial set with one element.
    intro h
    refine ⟨ULift.{w} PUnit, fun _ => ⊥_ C, fun A => ?_⟩
    exact ⟨ULift.up PUnit.unit, ⟨initial.to A⟩⟩
  · -- A weakly initial set and wide equalizers give an initial object.
    rintro ⟨ι, B, hB⟩
    obtain ⟨T, hT⟩ :=
      has_weakly_initial_of_weakly_initial_set_and_hasProducts
        (C := C) hB
    exact
      hasInitial_of_weakly_initial_and_hasWideEqualizers (C := C) hT

end WeakUniversality

end

end CategoriesBook.Ch10
