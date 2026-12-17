import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic

/-!
# Categories for the Working Mathematician — Chapter XI, Lean companion

The discrete braided monoidal category example.
-/

namespace CategoriesBook.Ch11

universe u v

open CategoryTheory
open CategoryTheory.MonoidalCategory

/-! ## 6. Perspectives -/

section Perspectives

/-- Example: the discrete category on a commutative monoid is braided
monoidal. -/
@[instance_reducible]
noncomputable def discreteBraided
    (M : Type u)
    [CommMonoid M] :
    BraidedCategory (Discrete M) :=
  inferInstance

end Perspectives

end CategoriesBook.Ch11
