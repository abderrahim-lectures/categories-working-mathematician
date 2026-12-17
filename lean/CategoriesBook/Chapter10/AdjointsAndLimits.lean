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

/-! ## 1. Adjoints and limits -/

section AdjointsLimits

variable {J C : Type*} [Category* J] [Category* C]

/-- The cone over `F` obtained by restricting a cone over the identity functor. -/
def coneOfConeId (F : J ⥤ C) (c : Cone (𝟭 C)) : Cone F where
  pt := c.pt
  π :=
    { app := fun j => c.π.app (F.obj j)
      naturality := fun {j j'} f => by
        -- The constant functor maps every morphism to an identity.
        rw [Functor.const_obj_map]
        -- Use the cone condition for `c` at the morphism `F.map f`.
        exact (Category.id_comp _).trans (c.w (F.map f)).symm }

-- Lean proof of Lemma 10.1 (initial object from a limiting cone).
/-- Lemma 10.1.1 (Mac Lane, X.1). If `λ : d ⟶ Id_C` is a cone over the identity
functor and `λF` is a limiting cone for `F : J ⥤ C`, then `d` is initial in `C`. -/
def initial_of_cone_id_limit
    (F : J ⥤ C)
    (c : Cone (𝟭 C))
    (hc : IsLimit (coneOfConeId F c)) :
    IsInitial c.pt := by
  -- Show that the component of `c` at the cone point is the identity.
  have hself : c.π.app c.pt = 𝟙 c.pt := by
    -- Check equality on every component of the limit cone.
    apply hc.hom_ext
    intro j
    change c.π.app c.pt ≫ c.π.app (F.obj j) = 𝟙 c.pt ≫ c.π.app (F.obj j)
    rw [Category.id_comp]
    exact c.w (c.π.app (F.obj j))
  -- The unique map to an object `c'` is the component `c.π.app c'`.
  refine IsInitial.ofUniqueHom (fun c' => c.π.app c') ?_
  intro c' f
  -- Use `hself` and the cone condition to identify `f`.
  calc f = 𝟙 c.pt ≫ f := (Category.id_comp f).symm
    _ = c.π.app c.pt ≫ f := by rw [hself]
    _ = c.π.app c' := c.w f

end AdjointsLimits

-- Lean proof of Theorem 10.2 (comma-category criterion).
/-- Theorem 10.1.2 (Mac Lane, X.1): the comma-category criterion for a left
adjoint. The limit form with preservation of limits is stated in the text. -/
theorem left_adjoint_iff_initial_comma
    {A X : Type*} [Category* A] [Category* X]
    (G : A ⥤ X) :
    G.IsRightAdjoint ↔ ∀ x : X, HasInitial (StructuredArrow x G) :=
  -- This is the library form of the comma-category criterion.
  isRightAdjoint_iff_hasInitial_structuredArrow

end

end CategoriesBook.Ch10
