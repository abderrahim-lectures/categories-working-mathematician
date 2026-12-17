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

/-! ## 6. Density -/

section Density

-- Lean definition: dense functor (Definition 10.30).
/-- Definition 10.6.1 (Mac Lane, X.6): a functor `K` is dense when every object
of its target is the canonical colimit of the objects `K m`. -/
abbrev IsDense
    {M C : Type*} [Category* M] [Category* C]
    (K : M ⥤ C) :
    Prop :=
  Functor.IsDense K

-- Lean definition: codense functor (Definition 10.32).
/-- Definition 10.6.1 (dual, Mac Lane, X.6): `K` is codense when `K.op` is
dense, equivalently when the canonical limit formula holds. -/
def IsCodense
    {M C : Type*} [Category* M] [Category* C]
    (K : M ⥤ C) :
    Prop :=
  -- A functor is codense when its opposite is dense.
  Functor.IsDense K.op

/-- Density is equivalent to the identity functor being a pointwise left Kan
extension of `K` along itself. -/
theorem isDense_iff_pointwiseLeftKanExtension
    {M C : Type*} [Category* M] [Category* C]
    (K : M ⥤ C) :
    IsDense K ↔
      Nonempty
        (Functor.LeftExtension.mk (𝟭 C)
          (Functor.rightUnitor K).inv).IsPointwiseLeftKanExtension :=
  -- The library states the pointwise left Kan criterion.
  Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension K

-- Lean proof of Proposition 10.33 (codensity as a pointwise right Kan extension).
/-- Proposition 10.6.2 (Mac Lane, X.6), in dual form: `K` is codense if and
only if the identity functor on the opposite category is a pointwise left Kan
extension of `K.op` along itself. -/
theorem codense_iff_pointwiseLeftKanExtension
    {M C : Type*} [Category* M] [Category* C]
    (K : M ⥤ C) :
    IsCodense K ↔
      Nonempty
        (Functor.LeftExtension.mk (𝟭 Cᵒᵖ)
          (Functor.rightUnitor K.op).inv).IsPointwiseLeftKanExtension :=
  -- Apply the dense criterion to the opposite functor.
  Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension K.op

-- Lean proof of Proposition 10.34 (restricted Yoneda is full and faithful).
/-- Proposition 10.6.3 (Mac Lane, X.6): `K` is codense if and only if
`c ↦ C(c, K -)` is full and faithful on the opposite category. -/
theorem codense_iff_restrictedYoneda_fullyFaithful
    {M C : Type*} [Category* M] [Category* C]
    (K : M ⥤ C) [K.Full] :
    IsCodense K ↔ Nonempty (Presheaf.restrictedYoneda K.op).FullyFaithful :=
  -- Apply the dense criterion to the opposite functor.
  Functor.isDense_iff_fullyFaithful_restrictedYoneda (F := K.op)

-- Lean proof of Corollary 10.35 (the co-Yoneda embedding is dense).
/-- Corollary 10.6.4 (Mac Lane, X.6): the co-Yoneda embedding is dense, the
dual statement of the Yoneda embedding being codense. -/
theorem coyoneda_isDense
    {C : Type u} [Category.{v} C] :
    Functor.IsDense (coyoneda.{v} (C := C)) :=
  inferInstance

-- Lean proof of Corollary 10.35 (the Yoneda embedding is dense).
/-- The Yoneda embedding is dense. -/
theorem yoneda_isDense
    {C : Type u} [Category.{v} C] :
    Functor.IsDense (yoneda (C := C)) :=
  inferInstance

end Density

end

end CategoriesBook.Ch10
