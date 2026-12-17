import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Algebra.Category.MonCat.Adjunctions
import Mathlib.Topology.Category.CompactlyGenerated
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Categories for the Working Mathematician — Chapter VII: Monads

Lean companion for Chapter VII, Section 6. Each declaration matches a
`\lean{...}` tag in the LaTeX chapter: comonads in Mac Lane's notation and
their coassociativity and counit laws.
-/

namespace CategoriesBook.Ch7

universe u v

open CategoryTheory
open scoped CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalCategory

/-! ## 6. Monads and homology -/

-- Lean definition: comonad.
/-- A comonad on a category `A`, in Mac Lane's notation `⟨L, ε, δ⟩`. -/
abbrev comonadOn (A : Type u) [Category.{v} A] :=
  Comonad A

-- Lean proof: coassociativity of a comonad.
/-- Coassociativity of a comonad. -/
theorem comonad_coassoc
    {A : Type u} [Category.{v} A] (L : Comonad A) (X : A) :
    L.δ.app X ≫ L.map (L.δ.app X) =
      L.δ.app X ≫ L.δ.app (L.obj X) :=
  L.coassoc X

-- Lean proof: the left counit law of a comonad.
/-- The left counit law of a comonad. -/
theorem comonad_left_counit
    {A : Type u} [Category.{v} A] (L : Comonad A) (X : A) :
    L.δ.app X ≫ L.ε.app (L.obj X) = 𝟙 (L.obj X) :=
  L.left_counit X

-- Lean proof: the right counit law of a comonad.
/-- The right counit law of a comonad. -/
theorem comonad_right_counit
    {A : Type u} [Category.{v} A] (L : Comonad A) (X : A) :
    L.δ.app X ≫ L.map (L.ε.app X) = 𝟙 (L.obj X) :=
  L.right_counit X

end CategoriesBook.Ch7
