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

Monads and comonads defined by an adjunction, with the monad laws (Section 1).

Each public declaration here matches a `\lean{...}` tag in the LaTeX chapter.
The chapter is Mac Lane, *Categories for the Working Mathematician*,
Chapter VI, "Monads and Algebras".
-/

namespace CategoriesBook.Ch6

universe u v

open CategoryTheory Limits

/-! ## 1. Monads in a category -/

-- Lean proof of Theorem 6.3 (every adjunction defines a monad).
/-- Every adjunction `F ⊣ G` defines a monad on the source category. -/
def monadOfAdjunction
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) :
    Monad C :=
  -- The monad is already part of the adjunction structure.
  h.toMonad

-- Lean proof of Remark 6.4 (the associative law of a monad).
/-- The associative law for the multiplication of a monad. -/
theorem monadAssocLaw
    {C : Type u} [Category.{v} C]
    (T : Monad C) (X : C) :
    T.map (T.μ.app X) ≫ T.μ.app X =
      T.μ.app (T.obj X) ≫ T.μ.app X :=
  -- This is the associativity field of the monad.
  T.assoc X

-- Lean proof of Remark 6.4 (the left unit law of a monad).
/-- The left unit law for a monad: `η` after `T` is the identity. -/
theorem monadUnitLawLeft
    {C : Type u} [Category.{v} C]
    (T : Monad C) (X : C) :
    T.η.app (T.obj X) ≫ T.μ.app X = 𝟙 (T.obj X) :=
  -- This is the left unit field of the monad.
  T.left_unit X

-- Lean proof of Remark 6.4 (the right unit law of a monad).
/-- The right unit law for a monad: `T` after `η` is the identity. -/
theorem monadUnitLawRight
    {C : Type u} [Category.{v} C]
    (T : Monad C) (X : C) :
    T.map (T.η.app X) ≫ T.μ.app X = 𝟙 (T.obj X) :=
  -- This is the right unit field of the monad.
  T.right_unit X

-- Lean proof of Proposition 6.6 (adjunctions define comonads).
/-- Every adjunction defines a comonad on its target category. -/
def comonadOfAdjunction
    {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) :
    Comonad D :=
  -- The comonad is already part of the adjunction structure.
  h.toComonad

end CategoriesBook.Ch6
