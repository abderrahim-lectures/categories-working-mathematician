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

/-! ## 3. The Kan extension -/

section KanExtension

-- Lean definition: right Kan extension (Definition 10.5).
/-- Definition 10.3.1 (Mac Lane, X.3): a right Kan extension `R` of `T`
along `K`, with counit `ε : K ⋙ R ⟶ T`. -/
abbrev IsRightKanExtension
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    {K : M ⥤ C} {T : M ⥤ A}
    (R : C ⥤ A) (ε : K ⋙ R ⟶ T) :
    Prop :=
  Functor.IsRightKanExtension R ε

-- Lean definition: left Kan extension (Definition 10.12).
/-- Definition 10.3.1 (continued): a left Kan extension `L` of `T` along `K`,
with unit `η : T ⟶ K ⋙ L`. -/
abbrev IsLeftKanExtension
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    {K : M ⥤ C} {T : M ⥤ A}
    (L : C ⥤ A) (η : T ⟶ K ⋙ L) :
    Prop :=
  Functor.IsLeftKanExtension L η

-- Lean proof of Theorem 10.8 (right Kan extension as a pointwise limit).
/-- Theorem 10.3.2 (Mac Lane, X.3): the right Kan extension is computed by
the pointwise limit over `(c ↓ K)`. The pointwise right Kan extension is a
right Kan extension. -/
theorem rightKanExtension_limit_formula
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.HasPointwiseRightKanExtension T] :
    (K.pointwiseRightKanExtension T).IsRightKanExtension
      (K.pointwiseRightKanExtensionCounit T) :=
  inferInstance

-- Lean proof of Theorem 10.8 (the value at an object).
/-- Formula (10.3.3): the value of the pointwise right Kan extension at `c`
is the limit of `T` over `(c ↓ K)`. -/
lemma rightKanExtension_obj_eq_limit
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.HasPointwiseRightKanExtension T]
    (c : C) :
    (K.pointwiseRightKanExtension T).obj c =
      limit (StructuredArrow.proj c K ⋙ T) :=
  -- Both sides are definitionally equal.
  rfl

-- Lean proof of Theorem 10.14 (left Kan extension as a pointwise colimit).
/-- Formula (10.3.10): the pointwise left Kan extension is computed by the
colimit over `(K ↓ c)`. It is a left Kan extension. -/
theorem leftKanExtension_colimit_formula
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.HasPointwiseLeftKanExtension T] :
    (K.pointwiseLeftKanExtension T).IsLeftKanExtension
      (K.pointwiseLeftKanExtensionUnit T) :=
  inferInstance

-- Lean proof of Theorem 10.14 (the value at an object).
/-- Formula (10.3.10), explicit value at an object: the value of the
pointwise left Kan extension at `c` is the colimit over `(K ↓ c)`. -/
lemma leftKanExtension_obj_eq_colimit
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.HasPointwiseLeftKanExtension T]
    (c : C) :
    (K.pointwiseLeftKanExtension T).obj c =
      colimit (CostructuredArrow.proj K c ⋙ T) :=
  -- Both sides are definitionally equal.
  rfl

-- Lean proof of Corollary 10.9 (existence of right Kan extensions).
/-- Corollary 10.3.3 (Mac Lane, X.3): existence of pointwise limits gives a
right Kan extension. -/
theorem hasRightKanExtension_of_pointwise
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.HasPointwiseRightKanExtension T] :
    K.HasRightKanExtension T :=
  inferInstance

-- Lean proof of Corollary 10.15 (existence of left Kan extensions).
/-- Corollary 10.3.3, left Kan version. -/
theorem hasLeftKanExtension_of_pointwise
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.HasPointwiseLeftKanExtension T] :
    K.HasLeftKanExtension T :=
  inferInstance

-- Lean proof of Corollary 10.10 (counit is an isomorphism).
/-- Corollary 10.3.4 (Mac Lane, X.3): if `K` is full and faithful, the counit
of a pointwise right Kan extension is an isomorphism. -/
theorem rightKanExtension_counit_iso_of_full_faithful
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.Full] [K.Faithful]
    [K.HasPointwiseRightKanExtension T] :
    IsIso (K.pointwiseRightKanExtensionCounit T) :=
  -- Take the isomorphism part of the pointwise right Kan extension.
  (pointwiseRightKanExtensionIsPointwiseRightKanExtension K T).isIso_hom

-- Lean proof of Corollary 10.11 (a Kan extension that extends T).
/-- Corollary 10.3.6 (Mac Lane, X.3): for a full and faithful `K`, a pointwise
right Kan extension of `T` along `K` gives a functor that extends `T` up to
natural isomorphism and is a right Kan extension with that isomorphism as
counit. -/
theorem rightKanExtension_iso_extension_of_full_faithful
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C) (T : M ⥤ A)
    [K.Full] [K.Faithful]
    [K.HasPointwiseRightKanExtension T] :
    ∃ (R : C ⥤ A) (ε : K ⋙ R ⟶ T),
      IsIso ε ∧ R.IsRightKanExtension ε :=
  -- Use the pointwise extension, its counit, and the two results above.
  ⟨K.pointwiseRightKanExtension T,
    K.pointwiseRightKanExtensionCounit T,
    rightKanExtension_counit_iso_of_full_faithful K T,
    rightKanExtension_limit_formula K T⟩

-- Lean proof of Corollary 10.9 (the right adjoint).
/-- The right Kan extension functor `K.ran` is right adjoint to restriction
along `K` when every functor has a right Kan extension. -/
def kanExtension_ran_adjunction
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C)
    [∀ T : M ⥤ A, K.HasRightKanExtension T] :
    (whiskeringLeft M C A).obj K ⊣ K.ran (H := A) :=
  -- The library builds the adjunction from right Kan extensions.
  K.ranAdjunction A

-- Lean proof of Corollary 10.15 (the left adjoint).
/-- The left Kan extension functor `K.lan` is left adjoint to restriction
along `K` when every functor has a left Kan extension. -/
def kanExtension_lan_adjunction
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C)
    [∀ T : M ⥤ A, K.HasLeftKanExtension T] :
    K.lan (H := A) ⊣ (whiskeringLeft M C A).obj K :=
  -- The library builds the adjunction from left Kan extensions.
  K.lanAdjunction A

end KanExtension

/-! ## 4. Kan extensions as coends -/

section Coends

-- Lean proof of Proposition 10.13 (bijection for a left Kan extension).
/-- The bijection (10.3.9), `Nat(Lan_K T, S) ≅ Nat(T, S K)`, obtained from the
left Kan extension adjunction. -/
def leftKanExtension_homEquiv
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C)
    [∀ T : M ⥤ A, K.HasLeftKanExtension T]
    (T : M ⥤ A) (S : C ⥤ A) :
    (K.lan.obj T ⟶ S) ≃ (T ⟶ K ⋙ S) :=
  -- Evaluate the left Kan extension adjunction at `T` and `S`.
  (K.lanAdjunction A).homEquiv T S

-- Lean proof of Proposition 10.6 (bijection for a right Kan extension).
/-- The bijection (10.3.2), `Nat(S, Ran_K T) ≅ Nat(S K, T)`, obtained from the
right Kan extension adjunction. -/
def rightKanExtension_homEquiv
    {M C A : Type*}
    [Category* M] [Category* C] [Category* A]
    (K : M ⥤ C)
    [∀ T : M ⥤ A, K.HasRightKanExtension T]
    (S : C ⥤ A) (T : M ⥤ A) :
    (S ⟶ K.ran.obj T) ≃ (K ⋙ S ⟶ T) :=
  -- Take the inverse of the right Kan extension adjunction bijection.
  ((K.ranAdjunction A).homEquiv S T).symm

end Coends

end

end CategoriesBook.Ch10
