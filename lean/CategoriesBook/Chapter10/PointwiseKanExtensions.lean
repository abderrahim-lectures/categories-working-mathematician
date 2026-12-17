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

/-! ## 5. Pointwise Kan extensions -/

section PointwiseKanExtensions

-- Lean definition: preservation of a right Kan extension (Definition 10.22).
/-- Definition 10.5.1 (Mac Lane, X.5): a functor `G` preserves a right Kan
extension when the image with the image counit is again a right Kan extension. -/
abbrev PreservesRightKanExtension
    {M C A X : Type*}
    [Category* M] [Category* C] [Category* A] [Category* X]
    (G : A ⥤ X) (T : M ⥤ A) (K : M ⥤ C) :
    Prop :=
  Functor.PreservesRightKanExtension G T K

-- Lean definition: pointwise right Kan extension (Definition 10.25).
/-- Definition 10.5.2 (Mac Lane, X.5): a right Kan extension is pointwise when
the limit over `(c ↓ K)` exists and gives its value at every `c`. -/
def IsPointwiseRightKanExtension
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    {K : M ⥤ C} {T : M ⥤ A}
    (R : C ⥤ A) (ε : K ⋙ R ⟶ T) :
    Prop :=
  -- Package `R` and `ε` as a right extension and use the library notion.
  Nonempty (Functor.RightExtension.mk R ε).IsPointwiseRightKanExtension

-- Lean definition: pointwise left Kan extension (Definition 10.25).
/-- Definition 10.5.2, left Kan version: a left Kan extension is pointwise
when the colimit over `(K ↓ c)` exists and gives its value at every `c`. -/
def IsPointwiseLeftKanExtension
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    {K : M ⥤ C} {T : M ⥤ A}
    (L : C ⥤ A) (η : T ⟶ K ⋙ L) :
    Prop :=
  -- Package `L` and `η` as a left extension and use the library notion.
  Nonempty (Functor.LeftExtension.mk L η).IsPointwiseLeftKanExtension

-- Lean proof of Theorem 10.23 (right adjoints preserve right Kan extensions).
/-- Theorem 10.5.3 (Mac Lane, X.5): a right adjoint preserves right Kan
extensions. -/
theorem rightAdjoint_preserves_rightKanExtension
    {M C A X : Type*}
    [Category* M] [Category* C] [Category* A] [Category* X]
    (G : A ⥤ X) [G.IsRightAdjoint]
    (T : M ⥤ A) (K : M ⥤ C) :
    Functor.PreservesRightKanExtension G T K :=
  -- The library supplies this instance for right adjoints.
  inferInstance

/-- Dual of the previous theorem: a left adjoint preserves left Kan extensions. -/
theorem leftAdjoint_preserves_leftKanExtension
    {M C A X : Type*}
    [Category* M] [Category* C] [Category* A] [Category* X]
    (F : A ⥤ X) [F.IsLeftAdjoint]
    (T : M ⥤ A) (K : M ⥤ C) :
    Functor.PreservesLeftKanExtension F T K :=
  -- The library supplies this instance for left adjoints.
  inferInstance

-- Lean proof of Theorem 10.26 (pointwise right Kan extensions).
/-- Theorem 10.5.4 (Mac Lane, X.5): `T` has a pointwise right Kan extension
along `K` if and only if the limit of `(c ↓ K) → M → A` exists for every `c`. -/
theorem pointwiseRightKanExtension_exists_iff
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A) :
    (∃ (R : C ⥤ A) (ε : K ⋙ R ⟶ T),
      IsPointwiseRightKanExtension R ε) ↔
      K.HasPointwiseRightKanExtension T := by
  constructor
  · -- A pointwise right Kan extension gives the pointwise limits.
    rintro ⟨R, ε, h⟩
    exact
      Functor.RightExtension.IsPointwiseRightKanExtension.hasPointwiseRightKanExtension
        h.some
  · -- Pointwise limits build a pointwise right Kan extension.
    intro h
    exact
      ⟨K.pointwiseRightKanExtension T,
        K.pointwiseRightKanExtensionCounit T,
        ⟨pointwiseRightKanExtensionIsPointwiseRightKanExtension K T⟩⟩

-- Lean proof of the left Kan version of Theorem 10.26 (pointwise left Kan extensions).
/-- Theorem 10.5.4, left Kan version: `T` has a pointwise left Kan extension
along `K` if and only if the colimit of `(K ↓ c) → M → A` exists for every `c`. -/
theorem pointwiseLeftKanExtension_exists_iff
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A) :
    (∃ (L : C ⥤ A) (η : T ⟶ K ⋙ L),
      IsPointwiseLeftKanExtension L η) ↔
      K.HasPointwiseLeftKanExtension T := by
  constructor
  · -- A pointwise left Kan extension gives the pointwise colimits.
    rintro ⟨L, η, h⟩
    exact
      Functor.LeftExtension.IsPointwiseLeftKanExtension.hasPointwiseLeftKanExtension
        h.some
  · -- Pointwise colimits build a pointwise left Kan extension.
    intro h
    exact
      ⟨K.pointwiseLeftKanExtension T,
        K.pointwiseLeftKanExtensionUnit T,
        ⟨pointwiseLeftKanExtensionIsPointwiseLeftKanExtension K T⟩⟩

end PointwiseKanExtensions

end

end CategoriesBook.Ch10
