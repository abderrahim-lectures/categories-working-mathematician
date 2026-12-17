import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic
import CategoriesBook.Chapter11.SymmetricMonoidal

/-!
# Categories for the Working Mathematician — Chapter XI, Lean companion

Monoidal functors.
-/

namespace CategoriesBook.Ch11

universe u v

open CategoryTheory
open CategoryTheory.MonoidalCategory

/-! ## 2. Monoidal functors -/

section MonoidalFunctors

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
variable {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]

-- Lean definition: monoidal functor.
/-- The data of a monoidal functor `(F, F₂, F₀)` of Mac Lane XI.2. The fields
are the unit map `ε : e' ⟶ F e` and the tensor map
`μ a b : F a ⊗ F b ⟶ F(a ⊗ b)`. -/
abbrev MonoidalFunctorData
    {F : C ⥤ D} :=
  F.LaxMonoidal

-- Lean definition: strong monoidal functor.
/-- A strong monoidal functor has invertible unit and tensor maps. -/
abbrev StrongMonoidalFunctor
    {F : C ⥤ D} :=
  F.Monoidal

-- Lean definition: monoidal natural transformation.
/-- A monoidal natural transformation between two monoidal functors. -/
abbrev MonoidalNaturalTransformation
    {F G : C ⥤ D}
    [F.LaxMonoidal]
    [G.LaxMonoidal]
    (θ : F ⟶ G) :=
  NatTrans.IsMonoidal θ

/-- The tensor map of a monoidal functor is natural in both variables. -/
theorem monoidalFunctor_tensor_natural
    {F : C ⥤ D}
    [F.LaxMonoidal]
    {a b a' b' : C}
    (f : a ⟶ a')
    (g : b ⟶ b') :
    (F.map f ⊗ₘ F.map g) ≫ Functor.LaxMonoidal.μ F a' b' =
      Functor.LaxMonoidal.μ F a b ≫ F.map (f ⊗ₘ g) :=
  Functor.LaxMonoidal.μ_natural F f g

/-- The unit map of a monoidal functor satisfies the left unit condition. -/
theorem monoidalFunctor_left_unit
    {F : C ⥤ D}
    [F.LaxMonoidal]
    (a : C) :
    (λ_ (F.obj a)).hom =
      Functor.LaxMonoidal.ε F ▷ F.obj a ≫
        Functor.LaxMonoidal.μ F (𝟙_ C) a ≫
          F.map (λ_ a).hom :=
  Functor.LaxMonoidal.left_unitality F a

/-- The tensor map of a monoidal functor satisfies associativity. -/
theorem monoidalFunctor_associativity
    {F : C ⥤ D}
    [F.LaxMonoidal]
    (a b c : C) :
    Functor.LaxMonoidal.μ F a b ▷ F.obj c ≫
        Functor.LaxMonoidal.μ F (a ⊗ b) c ≫ F.map (α_ a b c).hom =
      (α_ (F.obj a) (F.obj b) (F.obj c)).hom ≫
        F.obj a ◁ Functor.LaxMonoidal.μ F b c ≫
          Functor.LaxMonoidal.μ F a (b ⊗ c) :=
  Functor.LaxMonoidal.associativity F a b c

/-- The unit compatibility of a monoidal natural transformation (Mac Lane
XI.2 (6)). -/
theorem monoidalNatTrans_unit
    {F G : C ⥤ D}
    [F.LaxMonoidal]
    [G.LaxMonoidal]
    (θ : F ⟶ G)
    [NatTrans.IsMonoidal θ] :
    Functor.LaxMonoidal.ε F ≫ θ.app (𝟙_ C) = Functor.LaxMonoidal.ε G :=
  NatTrans.IsMonoidal.unit (τ := θ)

/-- The tensor compatibility of a monoidal natural transformation (Mac Lane
XI.2 (5)). -/
theorem monoidalNatTrans_tensor
    {F G : C ⥤ D}
    [F.LaxMonoidal]
    [G.LaxMonoidal]
    (θ : F ⟶ G)
    [NatTrans.IsMonoidal θ]
    (a b : C) :
    Functor.LaxMonoidal.μ F a b ≫ θ.app (a ⊗ b) =
      (θ.app a ⊗ₘ θ.app b) ≫ Functor.LaxMonoidal.μ G a b :=
  NatTrans.IsMonoidal.tensor (τ := θ) a b

-- Lean proof of Proposition 11.13 (composite of monoidal functors).
/-- The composite of two monoidal functors is monoidal. -/
@[instance_reducible]
def monoidalFunctorComp
    {E : Type u}
    [Category.{v} E]
    [MonoidalCategory.{v} E]
    (F : C ⥤ D)
    (G : D ⥤ E)
    [F.LaxMonoidal]
    [G.LaxMonoidal] :
    (F ⋙ G).LaxMonoidal :=
  -- The monoidal structure of the composite comes from the instances.
  inferInstance

-- Lean definition: braided monoidal functor.
/-- A braided monoidal functor commutes with the braidings, Mac Lane XI.2
(10). -/
theorem braidedFunctor_commutes_braiding
    {E : Type u}
    [Category.{v} E]
    [MonoidalCategory.{v} E]
    [BraidedCategory C]
    [BraidedCategory E]
    (F : C ⥤ E)
    [F.LaxBraided]
    (a b : C) :
    Functor.LaxMonoidal.μ F a b ≫ F.map (braiding a b).hom =
      (braiding (F.obj a) (F.obj b)).hom ≫
        Functor.LaxMonoidal.μ F b a :=
  Functor.LaxBraided.braided (F := F) a b

-- Lean definition: braided monoidal functor.
/-- A braided monoidal functor is a monoidal functor that preserves the
braidings (Mac Lane XI.2 (10)). -/
abbrev BraidedMonoidalFunctor
    {C D : Type u}
    [Category.{v} C]
    [Category.{v} D]
    [MonoidalCategory.{v} C]
    [MonoidalCategory.{v} D]
    [BraidedCategory C]
    [BraidedCategory D]
    (F : C ⥤ D) :=
  F.LaxBraided

end MonoidalFunctors

end CategoriesBook.Ch11
