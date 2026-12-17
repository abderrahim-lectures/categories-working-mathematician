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

The Kleisli adjunction of a monad (Section 5).

Each public declaration here matches a `\lean{...}` tag in the LaTeX chapter.
The chapter is Mac Lane, *Categories for the Working Mathematician*,
Chapter VI, "Monads and Algebras".
-/

namespace CategoriesBook.Ch6

universe u v

open CategoryTheory Limits

/-! ## 5. Free algebras for a monad -/

-- Lean proof of Theorem 6.24 (the Kleisli adjunction).
/-- Theorem 1 (Kleisli): the Kleisli adjunction of a monad `T`. -/
def kleisliAdjunction
    {C : Type u} [Category.{v} C]
    (T : Monad C) :
    Kleisli.Adjunction.toKleisli T ⊣ Kleisli.Adjunction.fromKleisli T :=
  -- Mathlib stores this adjunction as `Kleisli.Adjunction.adj`.
  Kleisli.Adjunction.adj T

-- Lean proof of Theorem 6.24 (the composite functors).
/-- The composite of the Kleisli adjunction's functors is the original endofunctor. -/
theorem kleisliComposite
    {C : Type u} [Category.{v} C]
    (T : Monad C) :
    Kleisli.Adjunction.toKleisli T ⋙ Kleisli.Adjunction.fromKleisli T =
      T.toFunctor := by
  -- Compare the two functors on objects and on morphisms.
  refine CategoryTheory.Functor.ext ?_ ?_
  · -- On objects, both functors are the identity.
    intro X
    rfl
  · -- On morphisms, unfold the Kleisli composition.
    intro X Y f
    dsimp [Kleisli.Adjunction.toKleisli, Kleisli.Adjunction.fromKleisli]
    rw [Category.id_comp, Category.comp_id, Functor.map_comp,
      Category.assoc, T.right_unit, Category.comp_id]

-- Lean proof of Theorem 6.24 (Kleisli composition).
/-- The composite in the Kleisli category, in terms of the underlying morphisms. -/
theorem kleisliComp_of
    {C : Type u} [Category.{v} C] {T : Monad C}
    {x y z : Kleisli T} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).of = f.of ≫ T.map g.of ≫ T.μ.app z.of :=
  -- This holds by definition of composition in the Kleisli category.
  rfl

end CategoriesBook.Ch6
