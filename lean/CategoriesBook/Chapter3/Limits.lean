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

This file holds products, limits, finite products and their canonical
isomorphisms from Chapter III, "Universals and Limits".
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace CategoriesBook.Ch3

universe u v

/-! ## 4. Products and limits -/

section ProductsAndLimits

variable {C : Type u} [Category.{v} C]

-- Lean definition: terminal object as an empty limit.
/-- Mathlib's `IsTerminal` is the limit of the empty diagram. -/
abbrev IsTerminalLimit (X : C) :=
  IsTerminal X

-- Lean definition: product diagram.
/-- A product diagram for two objects `a` and `b` with object `p`. -/
def IsProductDiagram
    {a b p : C} (p₁ : p ⟶ a) (p₂ : p ⟶ b) :
    Prop :=
  -- Every pair of arrows to `a` and `b` factors uniquely through `p`.
  ∀ {d : C} (f : d ⟶ a) (g : d ⟶ b),
    ∃! h : d ⟶ p, h ≫ p₁ = f ∧ h ≫ p₂ = g

-- Lean proof: the chosen binary product is a product diagram.
/-- Mathlib's binary product is a product diagram. -/
theorem prod_isProductDiagram
    (a b : C) [HasBinaryProduct a b] :
    IsProductDiagram
      (prod.fst : a ⨯ b ⟶ a)
      (prod.snd : a ⨯ b ⟶ b) := by
  intro d f g
  refine ⟨prod.lift f g, ⟨prod.lift_fst f g, prod.lift_snd f g⟩, ?_⟩
  intro h hh
  -- Two maps into a product are equal if their components agree.
  apply prod.hom_ext
  · rw [hh.1, prod.lift_fst]
  · rw [hh.2, prod.lift_snd]

-- Lean definition: limit as a universal cone.
/-- Mathlib's `IsLimit` is the universal property of a limit cone. -/
abbrev IsLimitCone
    {J : Type u} [Category.{v} J]
    {C' : Type u} [Category.{v} C']
    {F : J ⥤ C'} (t : Cone F) :=
  IsLimit t

-- Lean proof: limit cones are unique up to isomorphism.
/-- Limit cones of a functor are unique up to isomorphism. -/
theorem limit_unique
    {J : Type u} [Category.{v} J]
    {C' : Type u} [Category.{v} C']
    {F : J ⥤ C'} {t₁ t₂ : Cone F}
    (h₁ : IsLimitCone t₁) (h₂ : IsLimitCone t₂) :
    Nonempty (t₁.pt ≅ t₂.pt) :=
  ⟨h₁.conePointUniqueUpToIso h₂⟩

-- Lean definition: equalizer diagram.
/-- An equalizer diagram for a parallel pair `f g : b ⟶ a` and `e : d ⟶ b`. -/
def IsEqualizerDiagram
    {a b d : C} (f g : b ⟶ a) (e : d ⟶ b) :
    Prop :=
  -- `e` equalizes `f` and `g`, and every equalizing arrow factors uniquely.
  e ≫ f = e ≫ g ∧
    ∀ {c : C} (h : c ⟶ b), h ≫ f = h ≫ g →
      ∃! h' : c ⟶ d, h' ≫ e = h

-- Lean proof: the chosen equalizer is an equalizer diagram.
/-- Mathlib's equalizer is an equalizer diagram. -/
theorem equalizer_isEqualizerDiagram
    {a b : C} (f g : b ⟶ a) [HasEqualizer f g] :
    IsEqualizerDiagram f g (equalizer.ι f g) := by
  refine ⟨equalizer.condition f g, ?_⟩
  intro c h hh
  refine ⟨equalizer.lift h hh, equalizer.lift_ι h hh, ?_⟩
  intro h' hh'
  -- Two maps into an equalizer are equal if their components agree.
  apply equalizer.hom_ext
  rw [hh', equalizer.lift_ι]

-- Lean definition: pullback diagram.
/-- A pullback diagram for two arrows `f` and `g` with a common codomain. -/
def IsPullbackDiagram
    {P X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : P ⟶ X) (q : P ⟶ Y) :
    Prop :=
  IsPullback p q f g

-- Lean proof: the chosen pullback is a pullback diagram.
/-- Mathlib's pullback is a pullback diagram. -/
theorem pullback_isPullbackDiagram
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f g] :
    IsPullbackDiagram f g (pullback.fst f g) (pullback.snd f g) :=
  IsPullback.of_hasPullback f g

-- Lean definition: kernel pair.
/-- The kernel pair of an arrow `f` is the pullback of `f` with itself. -/
def IsKernelPair
    {a b d : C} (f : b ⟶ a) (p q : d ⟶ b) :
    Prop :=
  IsPullbackDiagram f f p q

end ProductsAndLimits

/-! ## 5. Categories with finite products -/

section FiniteProducts

variable {C : Type u} [Category.{v} C]

-- Lean proof: binary products and a terminal object give all finite products.
/-- Binary products and a terminal object give all finite products. -/
theorem finiteProducts_of_terminal_binary
    [HasBinaryProducts C] [HasTerminal C] :
    HasFiniteProducts C :=
  hasFiniteProducts_of_has_binary_and_terminal

-- Lean definition: diagonal map.
/-- The diagonal map `X ⟶ X ⨯ X`. -/
def diagonalMap (X : C) [HasBinaryProduct X X] : X ⟶ X ⨯ X :=
  prod.lift (𝟙 X) (𝟙 X)

-- Lean proof of the naturality of the diagonal.
/-- The diagonal map is natural in `X`. -/
theorem diagonalMap_natural
    {X Y : C} (f : X ⟶ Y)
    [HasBinaryProduct X X] [HasBinaryProduct Y Y] :
    diagonalMap X ≫ prod.map f f = f ≫ diagonalMap Y :=
  prod.diag_map f

-- Lean definition: the canonical product isomorphisms.
/-- Mac Lane's associator `a × (b × c) ≅ (a × b) × c`. -/
def productAssociator
    (a b c : C) [HasBinaryProducts C] :
    a ⨯ (b ⨯ c) ≅ (a ⨯ b) ⨯ c :=
  (prod.associator a b c).symm

-- Lean definition: the canonical product isomorphisms.
/-- The left unit isomorphism `⊤_ C ⨯ a ≅ a`. -/
def productLeftUnitor
    (a : C) [HasTerminal C] [HasBinaryProducts C] :
    (⊤_ C) ⨯ a ≅ a :=
  Limits.prod.leftUnitor a

-- Lean definition: the canonical product isomorphisms.
/-- The right unit isomorphism `a ⨯ ⊤_ C ≅ a`. -/
def productRightUnitor
    (a : C) [HasTerminal C] [HasBinaryProducts C] :
    a ⨯ (⊤_ C) ≅ a :=
  Limits.prod.rightUnitor a

end FiniteProducts

end CategoriesBook.Ch3
