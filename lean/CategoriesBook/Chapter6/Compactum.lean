import Mathlib.Algebra.Free
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.Monad.Coequalizer
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
import Mathlib.Topology.Category.Compactum
import Mathlib.Topology.Category.TopCat.Adjunctions

/-!
# Categories for the Working Mathematician — Chapter VI, Lean companion

Compact Hausdorff spaces and the ultrafilter monad (Section 9).

Each public declaration here matches a `\lean{...}` tag in the LaTeX chapter.
The chapter is Mac Lane, *Categories for the Working Mathematician*,
Chapter VI, "Monads and Algebras".
-/

namespace CategoriesBook.Ch6

universe u v

open CategoryTheory Limits

/-! ## 9. Compact Hausdorff spaces -/

noncomputable section

-- Lean proof of Theorem 6.38 (the comparison functor).
/-- The compare functor for the forgetful functor from compacta (algebras for the
ultrafilter monad) to `Type` is an isomorphism of categories.  Compacta are equivalent
to compact Hausdorff spaces. -/
theorem compactum_forget_monadic :
    Functor.IsIso (Monad.comparison Compactum.adj) where
  -- The functor is faithful and full on morphisms.
  faithful := { map_injective := fun {_ _} _ _ h => h }
  full := { map_surjective := fun {_ _} f => ⟨f, rfl⟩ }
  -- Check the condition on the objects.
  bijective_obj := by
    constructor
    · intro _ _ h
      exact h
    · intro X
      exact ⟨X, rfl⟩

end

-- Lean proof of Theorem 6.38 (the equivalence).
/-- Compacta are equivalent to compact Hausdorff spaces. -/
theorem compactum_equiv_compHaus :
    compactumToCompHaus.IsEquivalence :=
  -- This is the equivalence supplied by Mathlib.
  compactumToCompHaus.isEquivalence

end CategoriesBook.Ch6
