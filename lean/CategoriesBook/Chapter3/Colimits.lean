import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtCoyoneda

/-!
# Categories for the Working Mathematician — Chapter III, Lean companion

This file holds coproducts, coequalizers, pushouts, colimits of
representable functors and related notions of Chapter III,
"Universals and Limits".
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace CategoriesBook.Ch3

universe u v

/-! ## 3. Coproducts and colimits -/

section CoproductsAndColimits

variable {C : Type u} [Category.{v} C]

-- Lean definition: coproduct diagram.
/-- A coproduct diagram for two objects `a` and `b` with codomain `c`. -/
def IsCoproductDiagram
    {a b c : C} (i : a ⟶ c) (j : b ⟶ c) :
    Prop :=
  -- Every pair of arrows from `a` and `b` has a unique extension.
  ∀ (d : C) (f : a ⟶ d) (g : b ⟶ d),
    ∃! h : c ⟶ d, i ≫ h = f ∧ j ≫ h = g

-- Lean proof: the chosen coproduct is a coproduct diagram.
/-- Mathlib's binary coproduct is a coproduct diagram. -/
theorem coprod_isCoproductDiagram
    (a b : C) [HasBinaryCoproduct a b] :
    IsCoproductDiagram
      (coprod.inl : a ⟶ a ⨿ b)
      (coprod.inr : b ⟶ a ⨿ b) := by
  intro d f g
  refine ⟨coprod.desc f g, ⟨coprod.inl_desc f g, coprod.inr_desc f g⟩, ?_⟩
  intro h hh
  -- Two maps out of a coproduct are equal if their components agree.
  apply coprod.hom_ext
  · rw [hh.1, coprod.inl_desc]
  · rw [hh.2, coprod.inr_desc]

-- Lean definition: colimit as a universal cocone.
/-- Mathlib's `IsColimit` is the universal property of a colimit cocone. -/
abbrev IsColimitCocone
    {J : Type u} [Category.{v} J]
    {C' : Type u} [Category.{v} C']
    {F : J ⥤ C'} (t : Cocone F) :=
  IsColimit t

-- Lean proof: colimit cocones are unique up to isomorphism.
/-- Colimit cocones of a functor are unique up to isomorphism. -/
theorem colimit_unique
    {J : Type u} [Category.{v} J]
    {C' : Type u} [Category.{v} C']
    {F : J ⥤ C'} {t₁ t₂ : Cocone F}
    (h₁ : IsColimitCocone t₁) (h₂ : IsColimitCocone t₂) :
    Nonempty (t₁.pt ≅ t₂.pt) :=
  ⟨h₁.coconePointUniqueUpToIso h₂⟩

-- Lean definition: coequalizer diagram.
/-- A coequalizer diagram for a parallel pair `f g : a ⟶ b` and `u : b ⟶ e`. -/
def IsCoequalizerDiagram
    {a b e : C} (f g : a ⟶ b) (u : b ⟶ e) :
    Prop :=
  -- `u` equalizes `f` and `g`, and every equalizing arrow factors uniquely.
  f ≫ u = g ≫ u ∧
    ∀ {c : C} (h : b ⟶ c), f ≫ h = g ≫ h →
      ∃! h' : e ⟶ c, u ≫ h' = h

-- Lean proof: the chosen coequalizer is a coequalizer diagram.
/-- Mathlib's coequalizer is a coequalizer diagram. -/
theorem coequalizer_isCoequalizerDiagram
    {a b : C} (f g : a ⟶ b) [HasCoequalizer f g] :
    IsCoequalizerDiagram f g (coequalizer.π f g) := by
  refine ⟨coequalizer.condition f g, ?_⟩
  intro c h hh
  refine ⟨coequalizer.desc h hh, coequalizer.π_desc h hh, ?_⟩
  intro h' hh'
  -- Two maps out of a coequalizer are equal if their components agree.
  apply coequalizer.hom_ext
  rw [hh', coequalizer.π_desc]

-- Lean definition: pushout diagram.
/-- A pushout diagram for two arrows `f` and `g` with a common domain. -/
def IsPushoutDiagram
    {a b c r : C} (f : a ⟶ b) (g : a ⟶ c)
    (u : b ⟶ r) (v : c ⟶ r) :
    Prop :=
  IsPushout f g u v

-- Lean proof: the chosen pushout is a pushout diagram.
/-- Mathlib's pushout is a pushout diagram. -/
theorem pushout_isPushoutDiagram
    {a b c : C} (f : a ⟶ b) (g : a ⟶ c)
    [HasPushout f g] :
    IsPushoutDiagram f g (pushout.inl f g) (pushout.inr f g) :=
  IsPushout.of_hasPushout f g

-- Lean definition: cokernel pair.
/-- The cokernel pair of an arrow `f` is the pushout of `f` with itself. -/
def IsCokernelPair
    {a b r : C} (f : a ⟶ b) (u v : b ⟶ r) :
    Prop :=
  IsPushoutDiagram f f u v

end CoproductsAndColimits

/-! ## 7. Colimits of representable functors -/

section ColimitsOfRepresentables

variable {D : Type u} [Category.{v} D]

-- Lean definition: category of elements.
/-- The category of elements of a functor `K : D ⥤ Type v`. -/
abbrev categoryOfElements (K : D ⥤ Type v) :=
  Functor.Elements K

-- Lean proof: every functor is a colimit of representable functors.
/-- Any functor `K : D ⥤ Type v` is a colimit of representable functors. -/
def colimit_of_representables (K : D ⥤ Type v) :
    IsColimit (Functor.Elements.shrinkCoyonedaCocone K) :=
  Functor.Elements.isColimitShrinkCoyonedaCocone K

end ColimitsOfRepresentables

end CategoriesBook.Ch3
