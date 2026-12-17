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

Braided coherence.
-/

namespace CategoriesBook.Ch11

universe u v

open CategoryTheory
open CategoryTheory.MonoidalCategory

/-! ## 5. Braided coherence -/

section BraidedCoherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

-- Lean proof of Theorem 11.33 (Yang--Baxter form).
/-- The Yang--Baxter equation, that is, the braid relation for the braiding on
a triple tensor product. It is the formal core of the braid relation in
Mac Lane XI.4 (2) and XI.5. -/
theorem braiding_yang_baxter
    (X Y Z : C) :
    (α_ X Y Z).inv ≫ (braiding X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ (braiding X Z).hom ≫ (α_ Y Z X).inv ≫
          (braiding Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
      X ◁ (braiding Y Z).hom ≫ (α_ X Z Y).inv ≫
          (braiding X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
            Z ◁ (braiding X Y).hom :=
  BraidedCategory.yang_baxter X Y Z

end BraidedCoherence

end CategoriesBook.Ch11
