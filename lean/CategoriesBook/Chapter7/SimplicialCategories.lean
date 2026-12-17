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
# Categories for the Working Mathematician — Chapter VII: Simplicial category

Lean companion for Chapter VII, Section 5. Each declaration matches a
`\lean{...}` tag in the LaTeX chapter: Mathlib's simplex category, its face and
degeneracy maps, and simplicial objects.
-/

namespace CategoriesBook.Ch7

universe u v

open CategoryTheory
open scoped CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalCategory

/-! ## 5. The simplicial category -/

-- Lean definition: the simplicial category.
/-- Mathlib's model of the simplex category. Mathlib writes `⦋n⦌` for the
ordinal with `n + 1` points and monotone maps between `Fin (n + 1)`; Mac
Lane's ordinal `n` has `n` points, so the indices differ by one. Thus this
models `Δ⁺`, the positive ordinals, and omits the empty ordinal `0`. -/
abbrev DeltaCategory := SimplexCategory

-- Lean proof: the face-face simplicial identity.
/-- The first simplicial identity in the form stated by Mathlib:
`δ i ≫ δ j.succ = δ j ≫ δ i.castSucc` for `i ≤ j`. -/
theorem delta_comp_delta
    {n : Nat} {i j : Fin (n + 2)} (h : i ≤ j) :
    SimplexCategory.δ i ≫ SimplexCategory.δ j.succ =
      SimplexCategory.δ j ≫ SimplexCategory.δ i.castSucc :=
  SimplexCategory.δ_comp_δ h

-- Lean proof: the mixed simplicial identity (face then degeneracy).
/-- A face map followed by the matching degeneracy map is the identity. -/
theorem delta_comp_sigma_self
    {n : Nat} {i : Fin (n + 1)} :
    SimplexCategory.δ i.castSucc ≫ SimplexCategory.σ i =
      𝟙 (SimplexCategory.mk n) :=
  SimplexCategory.δ_comp_σ_self

-- Lean definition: simplicial object.
/-- A simplicial object in a category `X` is a contravariant functor from
the simplex category to `X`. -/
abbrev simplicialObjectIn (X : Type u) [Category.{v} X] :=
  SimplicialObject X

-- Lean proof: the face-face identity for simplicial objects.
/-- The face-face simplicial identity for a simplicial object. -/
theorem simplicialObject_delta_comp_delta
    {X : Type u} [Category.{v} X]
    (S : SimplicialObject X) {n : Nat} {i j : Fin (n + 2)} (h : i ≤ j) :
    S.δ j.succ ≫ S.δ i = S.δ i.castSucc ≫ S.δ j :=
  SimplicialObject.δ_comp_δ S h

end CategoriesBook.Ch7
