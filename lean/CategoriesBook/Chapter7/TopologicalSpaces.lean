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
# Categories for the Working Mathematician — Chapter VII: Topological spaces

Lean companion for Chapter VII, Sections 8 and 9. Each declaration matches a
`\lean{...}` tag in the LaTeX chapter: compactly generated Hausdorff spaces
and the loop space of a pointed space.
-/

namespace CategoriesBook.Ch7

universe u v

open CategoryTheory
open scoped CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalCategory

/-! ## 8. Compactly generated spaces -/

-- Lean definition: compactly generated Hausdorff space.
/-- A compactly generated Hausdorff space, matching the objects of Mac Lane's
`CGHaus`. Mathlib states compact generation as being coinduced by compact
Hausdorff spaces, which is equivalent to Mac Lane's closed-set definition. -/
def IsCompactlyGeneratedHausdorff (X : Type u) [TopologicalSpace X] :
    Prop :=
  UCompactlyGeneratedSpace.{u} X ∧ T2Space X

-- Lean definition: Mathlib's category of compactly generated spaces.
/-- The type of objects of Mathlib's category of compactly generated spaces.
That category does not carry the Hausdorff condition, so this is a weakened
stand-in for `CGHaus`. -/
abbrev compactlyGeneratedSpaces : Type (u + 1) :=
  CompactlyGenerated.{u, u}

/-! ## 9. Loops and suspensions -/

-- Lean definition: loop space.
/-- The loop space of a pointed topological space: paths from the base point
to itself. This matches the points of Mac Lane's `ΩX`, without the compactly
generated function-space topology (weakened form). -/
abbrev loopSpace (X : Type u) [TopologicalSpace X] (x : X) :=
  LoopSpace X x

end CategoriesBook.Ch7
