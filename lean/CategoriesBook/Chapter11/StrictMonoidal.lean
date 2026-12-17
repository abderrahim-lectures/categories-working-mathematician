import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic

/-!
# Categories for the Working Mathematician — Chapter XI, Lean companion

Strict monoidal categories.
-/

namespace CategoriesBook.Ch11

universe u v

open CategoryTheory
open CategoryTheory.MonoidalCategory

/-! ## 3. Strict monoidal categories -/

section StrictMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

-- Lean definition: strict monoidal category.
/-- A strict monoidal category: the tensor product is strictly associative and
strictly unital on objects, and the structure isomorphisms are the canonical
equality morphisms. -/
class StrictMonoidalCategory
    (C : Type u)
    [Category.{v} C]
    [MonoidalCategory.{v} C] : Prop where
  /-- The tensor product is strictly associative on objects. -/
  assoc_obj : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)
  /-- The associator is the canonical morphism for the object equality. -/
  associator_eq :
    ∀ X Y Z : C, (α_ X Y Z).hom = eqToHom (assoc_obj X Y Z)
  /-- The unit object is a strict left unit on objects. -/
  left_unit_obj : ∀ X : C, 𝟙_ C ⊗ X = X
  /-- The left unitor is the canonical morphism for the object equality. -/
  leftUnitor_eq : ∀ X : C, (λ_ X).hom = eqToHom (left_unit_obj X)
  /-- The unit object is a strict right unit on objects. -/
  right_unit_obj : ∀ X : C, X ⊗ 𝟙_ C = X
  /-- The right unitor is the canonical morphism for the object equality. -/
  rightUnitor_eq : ∀ X : C, (ρ_ X).hom = eqToHom (right_unit_obj X)

-- Lean proof of Theorem 11.20 (free monoidal category form).
/-- The monoidal coherence theorem in the form used by Mathlib: the free
monoidal category over a type is thin. This is the weak version we prove for
Mac Lane XI.3, Theorem 2. -/
theorem monoidal_coherence_free
    {A : Type u}
    {X Y : FreeMonoidalCategory A}
    (f g : X ⟶ Y) :
    f = g :=
  Subsingleton.elim f g

end StrictMonoidal

end CategoriesBook.Ch11
