import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic

/-!
# Categories for the Working Mathematician — Chapter XI, Lean companion

Symmetric monoidal categories.
-/

namespace CategoriesBook.Ch11

universe u v

open CategoryTheory
open CategoryTheory.MonoidalCategory

/-! ## 1. Symmetric monoidal categories -/

-- Lean definition: monoidal category.
/-- A monoidal category (Mac Lane XI.1): a category with a tensor product, a
unit object, and natural isomorphisms for associativity and the two unit laws,
satisfying the pentagon and triangle axioms. -/
abbrev MonoidalCategoryData
    (C : Type u)
    [Category.{v} C] :=
  CategoryTheory.MonoidalCategory.{v} C

section SymmetricMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

-- Lean definition: braided monoidal category.
/-- A braided monoidal category (Mac Lane XI.1): a monoidal category equipped
with a braiding satisfying the two hexagon identities. -/
abbrev BraidedMonoidalCategory
    (C : Type u)
    [Category.{v} C]
    [MonoidalCategory.{v} C] :=
  BraidedCategory C

-- Lean definition: braiding.
/-- The braiding isomorphism `γ_{a,b} : a ⊗ b ≅ b ⊗ a` of a braided
monoidal category. -/
def braiding
    [BraidedCategory C]
    (a b : C) :
    a ⊗ b ≅ b ⊗ a :=
  BraidedCategory.braiding a b

/-- The braiding is natural in both variables. -/
theorem braiding_naturality
    [BraidedCategory C]
    {X X' Y Y' : C}
    (f : X ⟶ X')
    (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (braiding X' Y').hom =
      (braiding X Y).hom ≫ (g ⊗ₘ f) :=
  BraidedCategory.braiding_naturality f g

/-- Compatibility of the braiding with the unit object, Mac Lane XI.1 (6). -/
theorem braiding_unit_condition
    [BraidedCategory C]
    (X : C) :
    (braiding X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom :=
  braiding_leftUnitor X

/-- The first hexagon of a braiding, Mac Lane XI.1 (7). -/
theorem braiding_hexagon_forward
    [BraidedCategory C]
    (X Y Z : C) :
    (α_ X Y Z).hom ≫ (braiding X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((braiding X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫
        (Y ◁ (braiding X Z).hom) :=
  BraidedCategory.hexagon_forward X Y Z

/-- The second hexagon of a braiding, Mac Lane XI.1 (7). -/
theorem braiding_hexagon_reverse
    [BraidedCategory C]
    (X Y Z : C) :
    (α_ X Y Z).inv ≫ (braiding (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (braiding Y Z).hom) ≫ (α_ X Z Y).inv ≫
        ((braiding X Z).hom ▷ Y) :=
  BraidedCategory.hexagon_reverse X Y Z

-- Lean definition: symmetric monoidal category.
/-- A symmetric monoidal category (Mac Lane XI.1 (8)): a braided monoidal
category in which the braiding is its own inverse. -/
abbrev SymmetricMonoidalCategory
    (C : Type u)
    [Category.{v} C]
    [MonoidalCategory.{v} C] :=
  SymmetricCategory C

-- Lean proof of Theorem 11.10 (involution and unit parts).
/-- The involution and unit parts of symmetric coherence (Mac Lane XI.1,
Theorem 1), the part formalized here. -/
theorem symmetric_coherence_basic
    [SymmetricCategory C]
    (a b : C) :
    (braiding a b).hom ≫ (braiding b a).hom = 𝟙 (a ⊗ b) ∧
      (braiding a (𝟙_ C)).hom ≫ (λ_ a).hom = (ρ_ a).hom :=
  -- The two parts are the symmetry and the left unitor of the braiding.
  ⟨SymmetricCategory.symmetry a b, braiding_leftUnitor a⟩

-- Lean proof of Proposition 11.7 (inverse of a braiding).
/-- The inverse of a braiding is again a braiding. -/
@[instance_reducible]
def inverseBraiding
    [BraidedCategory C] :
    BraidedCategory C :=
  -- The reverse braiding swaps the two arguments of the braiding.
  CategoryTheory.reverseBraiding C

-- Lean proof of Proposition 11.9 (both identities).
/-- In a symmetric monoidal category the braiding is its own inverse. -/
theorem symmetric_braiding_comp
    [SymmetricCategory C]
    (a b : C) :
    (braiding a b).hom ≫ (braiding b a).hom = 𝟙 (a ⊗ b) :=
  SymmetricCategory.symmetry a b

-- Lean proof of Proposition 11.9 (both identities).
/-- In a symmetric monoidal category the reverse braiding is the inverse of
the braiding. -/
theorem symmetric_braiding_swap_eq_inv
    [SymmetricCategory C]
    (a b : C) :
    (braiding b a).hom = (braiding a b).inv :=
  SymmetricCategory.braiding_swap_eq_inv_braiding a b

end SymmetricMonoidal

end CategoriesBook.Ch11
